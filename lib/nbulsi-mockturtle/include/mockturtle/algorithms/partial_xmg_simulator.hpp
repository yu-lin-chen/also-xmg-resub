#pragma once

#include <mockturtle/mockturtle.hpp>
#include <kitty/kitty.hpp>
#include <vector>
#include <random>
#include <cmath>

namespace mockturtle
{

template<class Ntk = xmg_network>
class partial_xmg_simulator
{
public: 
  using node = typename Ntk::node;
  using signal = typename Ntk::signal;
  using partial_tt = kitty::partial_truth_table;

public:
  
  void init( uint32_t num_pis, std::default_random_engine:: result_type seed = 1 )
  {
    assert( num_pis > 0u );

    uint64_t full_patterns = ( num_pis < 32 ) ? ( 1ull << num_pis ) :  UINT64_MAX;
    
    if ( full_patterns <= _num_patterns )
    {
      _num_patterns = full_patterns;
      _use_full_simulation = true;
      
      // std::cout << "[INFO] Using full simulation:  2^" << num_pis 
      //           << " = " << full_patterns << " patterns\n";
      
      for ( uint32_t i = 0; i < num_pis; ++i )
      {
        patterns. emplace_back( _num_patterns );
        kitty::create_nth_var( patterns. back(), i );
      }
    }
    else
    {
      _use_full_simulation = false;
      
      // std::cout << "[INFO] Using random simulation: " << _num_patterns 
      //           << " / 2^" << num_pis << " patterns\n";
      
      for ( uint32_t i = 0; i < num_pis; ++i )
      {
        patterns.emplace_back( _num_patterns );
        kitty::create_random( patterns.back(), seed + i );
      }
    }
  }

  explicit partial_xmg_simulator( Ntk const& ntk, uint32_t num_patterns )
    : _num_patterns( num_patterns )
    , _ntk( ntk )
    , _node_to_tt( ntk )
    , _use_full_simulation( false )
  {
    init( ntk.num_pis() );
  }

  /*! \brief Resize the node map when network grows */
  void resize()
  {
    _node_to_tt.resize();
  }

  partial_tt get_tt( signal const& f ) const
  {
    auto n = _ntk. get_node( f );
    
    // 安全检查：确保节点有 TT
    if ( !_node_to_tt.has( n ) )
    {
      throw std::runtime_error( "Node does not have truth table" );
    }
    
    auto tt = _node_to_tt[n];
    
    if ( _ntk.is_complemented( f ) )
    {
      return ~tt;
    }
    
    return tt;
  }

  partial_tt get_tt( node const& n ) const
  {
    if ( ! _node_to_tt.has( n ) )
    {
      throw std:: runtime_error( "Node does not have truth table" );
    }
    return _node_to_tt[n];
  }

  /*! \brief Safe version:  get TT or empty if not available */
  std::optional<partial_tt> get_tt_safe( node const& n ) const
  {
    if ( !_node_to_tt. has( n ) )
    {
      return std::nullopt;
    }
    return _node_to_tt[n];
  }

  uint32_t num_patterns() const
  {
    return _num_patterns;
  }

  bool is_full_simulation() const
  {
    return _use_full_simulation;
  }

  /*! \brief Check if a node has a valid truth table */
  bool has_tt( node const& n ) const
  {
    if ( !_node_to_tt.has( n ) )
    {
      return false;
    }
    auto tt = _node_to_tt[n];
    return tt.num_bits() == _num_patterns;
  }

  /*! \brief Set truth table for a node */
  void set_tt( node const& n, partial_tt const& tt )
  {
    _node_to_tt[n] = tt;
  }

  /*! \brief Simulate a single node (and its fanin cone if needed) */
  void simulate_node( node const& n )
  {
    // 确保 node_map 足够大
    resize();

    /* Skip if already simulated */
    if ( has_tt( n ) )
    {
      return;
    }

    /* Constants */
    if ( _ntk.is_constant( n ) )
    {
      _node_to_tt[n] = compute_constant( _ntk. constant_value( n ) );
      return;
    }

    /* PIs */
    if ( _ntk.is_pi( n ) )
    {
      // 查找 PI 索引
      uint32_t pi_index = 0;
      bool found = false;
      
      _ntk.foreach_pi( [&]( auto const& pi, auto i ) {
        if ( pi == n )
        {
          pi_index = i;
          found = true;
          return false;  /* stop */
        }
        return true;  /* continue */
      } );

      if ( found && pi_index < patterns.size() )
      {
        _node_to_tt[n] = patterns[pi_index];
      }
      else
      {
        // 如果找不到，创建一个随机模式
        partial_tt tt( _num_patterns );
        kitty::create_random( tt );
        _node_to_tt[n] = tt;
      }
      return;
    }

    /* Gates:  recursively simulate fanins first */
    std::vector<partial_tt> fanin_values;
    fanin_values.reserve( _ntk. fanin_size( n ) );

    _ntk.foreach_fanin( n, [&]( auto const& f ) {
      auto fanin_node = _ntk.get_node( f );
      
      /* Recursively simulate fanin if not done */
      if ( ! has_tt( fanin_node ) )
      {
        simulate_node( fanin_node );
      }

      /* Get fanin TT (with complementation) */
      auto fanin_tt = _node_to_tt[fanin_node];
      if ( _ntk. is_complemented( f ) )
      {
        fanin_values.push_back( ~fanin_tt );
      }
      else
      {
        fanin_values.push_back( fanin_tt );
      }
    } );

    /* Compute node function */
    _node_to_tt[n] = compute_xmg_function( n, fanin_values );
  }

  void simulate_nodes()
  {
    // 确保 node_map 足够大
    resize();

    // 1. 初始化常量
    auto const0 = _ntk.get_node( _ntk.get_constant( false ) );
    _node_to_tt[const0] = compute_constant( false );
    
    if ( _ntk. get_node( _ntk. get_constant( true ) ) != const0 )
    {
      auto const1 = _ntk.get_node( _ntk.get_constant( true ) );
      _node_to_tt[const1] = compute_constant( true );
    }
    
    // 2. 初始化 PI
    _ntk.foreach_pi( [&]( auto const& n, auto i ) {
      _node_to_tt[n] = patterns. at( i );
    } );

    // 3. 使用 topo_view 保证拓扑顺序遍历
    topo_view topo{ _ntk };
    topo.foreach_node( [&]( auto const& n ) {
      if ( _ntk.is_constant( n ) || _ntk.is_pi( n ) )
        return;

      std::vector<partial_tt> fanin_values;
      fanin_values.reserve( _ntk.fanin_size( n ) );
      
      _ntk.foreach_fanin( n, [&]( auto const& f ) {
        auto fanin_node = _ntk.get_node( f );
        auto fanin_tt = _node_to_tt[fanin_node];
        if ( _ntk. is_complemented( f ) )
        {
          fanin_values.push_back( ~fanin_tt );
        }
        else
        {
          fanin_values.push_back( fanin_tt );
        }
      } );
      
      _node_to_tt[n] = compute_xmg_function( n, fanin_values );
    } );
  }

private:
  partial_tt compute_constant( bool value ) const
  {
    partial_tt tt( _num_patterns );
    return value ? ~tt : tt;
  }

  partial_tt compute_xmg_function( node const& n, std::vector<partial_tt> const& fanin_tts ) const
  {
    // 检查是否是 XMG 特有的门类型
    if constexpr ( has_is_maj_v<Ntk> )
    {
      if ( _ntk.is_maj( n ) )
      {
        assert( fanin_tts.size() == 3 );
        return kitty:: ternary_majority( fanin_tts[0], fanin_tts[1], fanin_tts[2] );
      }
    }

    if constexpr ( has_is_xor3_v<Ntk> )
    {
      if ( _ntk.is_xor3( n ) )
      {
        assert( fanin_tts.size() == 3 );
        return fanin_tts[0] ^ fanin_tts[1] ^ fanin_tts[2];
      }
    }

    // 如果都不是，尝试使用通用 compute（如果可用）
    if constexpr ( has_compute_v<Ntk, partial_tt> )
    {
      return _ntk.compute( n, fanin_tts. begin(), fanin_tts.end() );
    }

    assert( false && "Unsupported gate type" );
    return partial_tt( _num_patterns );
  }

public:
  uint32_t _num_patterns;
  incomplete_node_map<partial_tt, Ntk> _node_to_tt;

private:
  Ntk const& _ntk;
  std::vector<partial_tt> patterns;
  bool _use_full_simulation;
};

// ============ Helper Functions ============

template<class Ntk>
incomplete_node_map<kitty::partial_truth_table, Ntk> const&
simulate_nodes_xmg( partial_xmg_simulator<Ntk>& sim )
{
  sim.simulate_nodes();
  return sim._node_to_tt;
}

template<class Ntk>
void simulate_node_xmg( partial_xmg_simulator<Ntk>& sim, 
                        typename Ntk::node const& n )
{
  sim.resize();  // 确保 map 足够大
  sim. simulate_node( n );
}

template<class Ntk>
kitty::partial_truth_table 
simulate_and_get_tt_xmg( partial_xmg_simulator<Ntk>& sim, 
                         typename Ntk:: node const& n )
{
  sim.resize();
  sim.simulate_node( n );
  return sim.get_tt( n );
}

} // namespace mockturtle