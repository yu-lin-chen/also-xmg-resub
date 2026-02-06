#pragma once

#include <mockturtle/mockturtle.hpp>
#include <mockturtle/algorithms/resubstitution.hpp>
#include <mockturtle/algorithms/circuit_validator.hpp>
#include "partial_xmg_simulator.hpp"
#include <kitty/operations.hpp>

namespace mockturtle
{

namespace detail
{

struct xmg_sim_resub_stats
{
  /*!  \brief Time for simulation.   */
  stopwatch<>:: duration time_sim{ 0 };

  /*! \brief Time for SAT solving.  */
  stopwatch<>::duration time_sat{ 0 };

  /*! \brief Time for functor (finding resubstitution candidates). */
  stopwatch<>:: duration time_functor{ 0 };

  /*! \brief Time for XOR3 search. */
  stopwatch<>:: duration time_xor3{ 0 };

  /*! \brief Time for MAJ search. */
  stopwatch<>::duration time_maj{ 0 };

  /*! \brief Time for 2-resub MAJ search. */
  stopwatch<>::duration time_div2{ 0 };

  /*!  \brief Number of patterns used.   */
  uint32_t num_pats{ 0 };

  /*! \brief Number of simulation matches.  */
  uint32_t num_sim_matches{ 0 };

  /*! \brief Number of successful resubstitutions. */
  uint32_t num_resub{ 0 };

  /*!  \brief Breakdown of resubstitution types. */
  uint32_t num_const{ 0 };
  uint32_t num_div0{ 0 };
  uint32_t num_div1_xor3{ 0 };
  uint32_t num_div1_maj{ 0 };
  uint32_t num_div2_maj{ 0 };

  /*! \brief Breakdown of 2-resub c synthesis. */
  uint32_t num_div2_c_xor3{ 0 };
  uint32_t num_div2_c_maj{ 0 };

  /*! \brief MAJ optimization stats. */
  uint64_t num_pairwise_checked{ 0 };
  uint64_t num_pairwise_rejected{ 0 };
  uint64_t num_pairwise_passed{ 0 };
  uint64_t num_maj_full_checked{ 0 };

void report() const
{
  fmt::print( "[i] <ResubEngine:     xmg_simulation_based_resub_engine>\n" );
  fmt::print( "[i]     ======== Stats ========\n" );
  fmt::print( "[i]     #patterns    = {:>6}\n", num_pats );
  fmt::print( "[i]     #sim matches = {:>6}\n", num_sim_matches );
  fmt::print( "[i]     #resub       = {:>6}\n", num_resub );
  fmt::print( "[i]       constant   = {:>6}\n", num_const );
  fmt::print( "[i]       div0       = {:>6}\n", num_div0 );
  fmt::print( "[i]       XOR3       = {:>6}\n", num_div1_xor3 );
  fmt::print( "[i]       MAJ        = {:>6}\n", num_div1_maj );
  //fmt::print( "[i]       2-MAJ      = {:>6}\n", num_div2_maj );
  
  if ( num_div2_maj > 0 )
  {
    fmt::print( "[i]         c by XOR3 = {:>6}\n", num_div2_c_xor3 );
    fmt::print( "[i]         c by MAJ  = {:>6}\n", num_div2_c_maj );
  }
  
  if ( num_pairwise_checked > 0 )
  {
    fmt::print( "[i]     ======== MAJ Two-Layer Filter ========\n" );
    fmt::print( "[i]     Pairwise checked  :    {:>10}\n", num_pairwise_checked );
    fmt::print( "[i]     Pairwise rejected :  {:>10} ({:.1f}%)\n",
                num_pairwise_rejected,
                100.0 * num_pairwise_rejected / static_cast<double>(num_pairwise_checked) );
    fmt::print( "[i]     Pairwise passed   :  {:>10} ({:.1f}%)\n",
                num_pairwise_passed,
                100.0 * num_pairwise_passed / static_cast<double>(num_pairwise_checked) );
    fmt::print( "[i]     MAJ full checked  :  {:>10}\n", num_maj_full_checked );
    
    // if ( num_pairwise_passed > 0 )
    // {
    //   double avg_third = static_cast<double>(num_maj_full_checked) / static_cast<double>(num_pairwise_passed);
    //   fmt::print( "[i]     Avg checks/pair   : {:.1f}\n", avg_third );
    // }
  }
  
  fmt::print( "[i]     ======== Runtime ========\n" );
  fmt::print( "[i]     functor     :    {:.2f} secs\n", to_seconds( time_functor ) );
  fmt::print( "[i]       XOR3 search :  {:.2f} secs\n", to_seconds( time_xor3 ) );
  fmt::print( "[i]       MAJ search  :  {:.2f} secs\n", to_seconds( time_maj ) );
 // fmt::print( "[i]       2-MAJ search :  {:.2f} secs\n", to_seconds( time_div2 ) );
  fmt::print( "[i]     simulation  :  {:.2f} secs\n", to_seconds( time_sim ) );
  fmt::print( "[i]     SAT solve   :  {:.2f} secs\n", to_seconds( time_sat ) );
  fmt::print( "[i]     =========================\n\n" );
}
};

template<typename Ntk, typename TT>
class xmg_sim_resub_functor
{
public:
  using node = typename Ntk::node;
  using signal = typename Ntk::signal;
  using index_list_t = large_xmg_index_list;

  explicit xmg_sim_resub_functor(
      Ntk& ntk,
      incomplete_node_map<TT, Ntk> const& tts,
      std::vector<node> const& divs,
      uint32_t num_divs,
      xmg_sim_resub_stats& st,
      uint32_t potential_gain )
    : ntk( ntk )
    , tts( tts )
    , divs( divs )
    , num_divs( num_divs )
    , st( st )
    , potential_gain( potential_gain )
  {}

  std::optional<index_list_t> operator()( node const& root )
  {
    auto const& tt_target = tts[root];
    index_list_t idl( num_divs );

    // 1. 常量
    if ( auto idx = try_const( tt_target ) )
    {
      ++st.num_const;
      idl.add_output( *idx );
      return idl;
    }

    // 2. 单除数
    if ( auto idx = try_div0( tt_target ) )
    {
      ++st.num_div0;
      idl. add_output( *idx );
      return idl;
    }
    // 4. MAJ (两层筛选，计时)
    std::optional<uint32_t> idx_maj;
    call_with_stopwatch( st.time_maj, [&]() {
      idx_maj = try_div1_maj( tt_target, idl );
    } );
    
    if ( idx_maj )
    {
      idl.add_output( *idx_maj );
      return idl;
    }


        // 3. XOR3 (计时)
    std::optional<uint32_t> idx_xor3;
    call_with_stopwatch( st.time_xor3, [&]() {
      idx_xor3 = try_div1( tt_target, idl );
    } );
    
    if ( idx_xor3 )
    {
      idl.add_output( *idx_xor3 );
      return idl;
    }



    // 5. 2-resub MAJ (反向推导)
    std::optional<uint32_t> idx_div2;
    call_with_stopwatch( st.time_div2, [&]() {
      idx_div2 = try_div2_maj( tt_target, idl );
    } );
    
    if ( idx_div2 )
    {
      idl.add_output( *idx_div2 );
      return idl;
    }

    return std::nullopt;
  }

private:
  std::optional<uint32_t> try_const( TT const& tt_target )
  {
    if ( kitty::is_const0( tt_target ) ) return 0u;
    if ( kitty::is_const0( ~tt_target ) ) return 1u;
    return std::nullopt;
  }

  std::optional<uint32_t> try_div0( TT const& tt_target )
  {
    for ( size_t i = 0; i < num_divs; ++i )
    {
      auto const& tt_d = tts[divs[i]];
      if ( tt_target == tt_d )
      {
        ++st.num_sim_matches;
        return ( i + 1 ) << 1;
      }
      if ( tt_target == ~tt_d )
      {
        ++st.num_sim_matches;
        return ( ( i + 1 ) << 1 ) | 1;
      }
    }
    return std::nullopt;
  }

  std::optional<uint32_t> try_div1( TT const& tt_target, index_list_t& idl )
  {
    if ( num_divs < 3 ) return std::nullopt;

    // 计算熵并排序
    auto target_rdb = static_cast<uint32_t>( absolute_distinguishing_power( tt_target ) );

    sorted_divs.clear();
    sorted_divs.reserve( num_divs );
    for ( uint32_t i = 0; i < num_divs; ++i )
    {
      const auto& tt = tts[divs[i]];
      sorted_divs.push_back( { i, static_cast<uint32_t>( relative_distinguishing_power( tt, tt_target ) ) } );
    }
    
    std::stable_sort( sorted_divs. rbegin(), sorted_divs.rend(), []( const auto& a, const auto& b ) {
      return ( a.entropy != b.entropy ) ? ( a.entropy < b.entropy ) : ( a.index < b.index );
    } );

    uint32_t search_limit = std::min( static_cast<uint32_t>( sorted_divs.size() ),
                                      static_cast<uint32_t>( potential_gain * 50 ) );

    // 三层循环枚举 XOR3
    for ( size_t i = 0; i < search_limit; ++i )
    {
      auto const idx0 = sorted_divs[i].index;
      auto const& tt0 = tts[divs[idx0]];
      uint32_t lit0 = ( idx0 + 1 ) << 1;

      int64_t db_s0 = sorted_divs[i].entropy;
      
      if ( 3 * db_s0 < target_rdb )
      {
        break;
      }
      
      int64_t bound0 = target_rdb - db_s0;

      for ( size_t j = i + 1; j < search_limit; ++j )
      {
        auto const idx1 = sorted_divs[j]. index;
        auto const& tt1 = tts[divs[idx1]];
        uint32_t lit1 = ( idx1 + 1 ) << 1;

        int64_t db_s1 = sorted_divs[j].entropy;
        if ( 2 * db_s1 < bound0 ) break;
        int64_t bound1 = bound0 - db_s1;

        for ( size_t k = j + 1; k < search_limit; ++k )
        {
          auto const idx2 = sorted_divs[k].index;
          auto const& tt2 = tts[divs[idx2]];
          uint32_t lit2 = ( idx2 + 1 ) << 1;

          int64_t db_s2 = sorted_divs[k].entropy;
          if ( db_s2 < bound1 ) break;
 
          // XOR3
          if ( tt_target == ( tt0 ^ tt1 ^ tt2 ) )
          {
            ++st.num_sim_matches;
            ++st.num_div1_xor3;
            return idl.add_xor3( lit0, lit1, lit2 );
          }
          
          // XNOR3
          if ( tt_target == ~( tt0 ^ tt1 ^ tt2 ) )
          {
            ++st.num_sim_matches;
            ++st.num_div1_xor3;
            return idl. add_xor3( lit0, lit1, lit2 ) | 1;
          }
      
      
          // for ( uint32_t polarity = 0; polarity < 8; ++polarity )
          // {
          //   TT tt0_use = ( polarity & 1 ) ? ~tt0 : tt0;
          //   TT tt1_use = ( polarity & 2 ) ? ~tt1 : tt1;
          //   TT tt2_use = ( polarity & 4 ) ? ~tt2 : tt2;
            
          //   uint32_t lit0_final = lit0 ^ ( polarity & 1 );
          //   uint32_t lit1_final = lit1 ^ ( ( polarity >> 1 ) & 1 );
          //   uint32_t lit2_final = lit2 ^ ( ( polarity >> 2 ) & 1 );
            
          //   auto tt_maj = kitty::ternary_majority( tt0_use, tt1_use, tt2_use );
            
          //   // MAJ
          //   if ( tt_target == tt_maj )
          //   {
          //     ++st.num_sim_matches;
          //     ++st.num_div1_maj;
          //     return idl.add_maj( lit0_final, lit1_final, lit2_final );
          //   }
            
          //   // ~MAJ (NOT-MAJ)
          //   if ( tt_target == ~tt_maj )
          //   {
          //     ++st.num_sim_matches;
          //     ++st.num_div1_maj;
          //     return idl.add_maj( lit0_final, lit1_final, lit2_final ) | 1;
          //   }
          // }
       
       
       
        }
      }
    }

    return std::nullopt;
  }

  std::optional<uint32_t> try_div1_maj( TT const& tt_target, index_list_t& idl )
  {
    if ( num_divs < 3 )
      return std::nullopt;

    // 确保 sorted_divs 已经计算（在 try_div1 中已排序）
    if ( sorted_divs.empty() )
    {
      sorted_divs.reserve( num_divs );
      for ( uint32_t i = 0; i < num_divs; ++i )
      {
        sorted_divs.push_back( { i, 0 } );
      }
    }

    uint32_t max_divs = num_divs;

    // 枚举前两个 divisor
    for ( size_t i = 0; i < max_divs; ++i )
    {
      auto const idx0 = sorted_divs[i].index;
      auto const& tt0 = tts[divs[idx0]];
      uint32_t lit0 = ( idx0 + 1 ) << 1;

      for ( size_t j = i + 1; j < max_divs; ++j )
      {
        auto const idx1 = sorted_divs[j].index;
        auto const& tt1 = tts[divs[idx1]];
        uint32_t lit1 = ( idx1 + 1 ) << 1;

        // 检查 4 种前两个输入的极性组合
        if ( auto res = check_pairwise_and_enumerate_third(
               tt_target, tt0, tt1, lit0, lit1, j, max_divs, idl ) )
        {
          return res;
        }

        if ( auto res = check_pairwise_and_enumerate_third(
               tt_target, ~tt0, tt1, lit0 ^ 1, lit1, j, max_divs, idl ) )
        {
          return res;
        }

        if ( auto res = check_pairwise_and_enumerate_third(
               tt_target, tt0, ~tt1, lit0, lit1 ^ 1, j, max_divs, idl ) )
        {
          return res;
        }

        if ( auto res = check_pairwise_and_enumerate_third(
               tt_target, ~tt0, ~tt1, lit0 ^ 1, lit1 ^ 1, j, max_divs, idl ) )
        {
          return res;
        }
      }
    }

    return std::nullopt;
  }

  std::optional<uint32_t> check_pairwise_and_enumerate_third(
    TT const& tt_target,
    TT const& tt0_polar,
    TT const& tt1_polar,
    uint32_t lit0_final,
    uint32_t lit1_final,
    size_t start_k,
    uint32_t max_divs,
    index_list_t& idl )
  {
    ++st.num_pairwise_checked;

    // ============================================
    // Layer 1: Pairwise Constraint (XOR + mask)
    // ============================================

    auto xor_mask = tt0_polar ^ tt1_polar;  // 01/10 位
    auto fixed_1 = tt0_polar & tt1_polar;   // 11 位
    auto fixed_0 = ~( xor_mask | fixed_1 ); // 00 位

    // 约束 1: fixed_0 (00) 的位，target 必须是 0
    if ( !  kitty::intersection_is_empty( tt_target, fixed_0 ) )
    {
      ++st.num_pairwise_rejected;
      return std::nullopt;
    }

    // 约束 2: fixed_1 (11) 的位，target 必须是 1
    if ( ! kitty::intersection_is_empty( ~tt_target, fixed_1 ) )
    {
      ++st.num_pairwise_rejected;
      return std::nullopt;
    }

    ++st.num_pairwise_passed;

    // ============================================
    // Layer 2: 使用 masks 快速计算 MAJ
    // ============================================

    for ( size_t k = start_k + 1; k < max_divs; ++k )
    {
      auto const idx2 = sorted_divs[k].index;
      auto const& tt2 = tts[divs[idx2]];
      uint32_t lit2 = ( idx2 + 1 ) << 1;

      ++st.num_maj_full_checked;

      // 优化公式:   MAJ(a, b, c) = fixed_1 | (c & xor_mask)
      auto c_masked = tt2 & xor_mask;
      auto tt_maj_pos = fixed_1 | c_masked;

      auto not_c_masked = ( ~tt2 ) & xor_mask;
      auto tt_maj_neg = fixed_1 | not_c_masked;

      // Case 1: MAJ(tt0_polar, tt1_polar, tt2)
      if ( tt_target == tt_maj_pos )
      {
        ++st.num_sim_matches;
        ++st. num_div1_maj;
        return idl.add_maj( lit0_final, lit1_final, lit2 );
      }

      // Case 2: ~MAJ(tt0_polar, tt1_polar, tt2)
      if ( tt_target == ~tt_maj_pos )
      {
        ++st.num_sim_matches;
        ++st.num_div1_maj;
        return idl.add_maj( lit0_final, lit1_final, lit2 ) | 1;
      }

      // Case 3: MAJ(tt0_polar, tt1_polar, ~tt2)
      if ( tt_target == tt_maj_neg )
      {
        ++st.num_sim_matches;
        ++st.num_div1_maj;
        return idl.add_maj( lit0_final, lit1_final, lit2 ^ 1 );
      }

      // Case 4: ~MAJ(tt0_polar, tt1_polar, ~tt2)
      if ( tt_target == ~tt_maj_neg )
      {
        ++st.num_sim_matches;
        ++st.num_div1_maj;
        return idl.add_maj( lit0_final, lit1_final, lit2 ^ 1 ) | 1;
      }
    }

    return std::nullopt;
  }

  // ============================================
  // 2-resub MAJ (反向推导)
  // ============================================

  std::optional<uint32_t> try_div2_maj( TT const& tt_target, index_list_t& idl )
  {
    static int processed = 0;
if (++processed % 100 == 0) {
    std::cout << "2-resub processed: " << processed  << std::endl;
}
    if ( num_divs < 5 ) return std::nullopt;  // 至少需要 5 个 divisors
   //if ( potential_gain > 3 ) return std::nullopt;  
    // 确保 sorted_divs 已计算
    if ( sorted_divs. empty() )
    {
      return std::nullopt;
    }
    
    uint32_t max_divs = std::min( num_divs, 20u );  // 限制搜索范围
    
    // 枚举前两个 divisors (a, b)
    for ( size_t i = 0; i < max_divs; ++i )
    {
      auto const idx_a = sorted_divs[i].index;
      auto const& tt_a = tts[divs[idx_a]];
      uint32_t lit_a = (idx_a + 1) << 1;
      
      for ( size_t j = i + 1; j < max_divs; ++j )
      {
        auto const idx_b = sorted_divs[j].index;
        auto const& tt_b = tts[divs[idx_b]];
        uint32_t lit_b = (idx_b + 1) << 1;
        
        // 枚举 4 种极性
        for ( uint32_t polarity = 0; polarity < 4; ++polarity )
        {
          TT tt_a_use = (polarity & 1) ? ~tt_a : tt_a;
          TT tt_b_use = (polarity & 2) ? ~tt_b : tt_b;
          uint32_t lit_a_final = lit_a ^ (polarity & 1);
          uint32_t lit_b_final = lit_b ^ ((polarity >> 1) & 1);
          
          // Pairwise Constraint
          auto xor_mask = tt_a_use ^ tt_b_use;
          auto fixed_1 = tt_a_use & tt_b_use;
          auto fixed_0 = ~(xor_mask | fixed_1);
          
          if ( !  kitty::intersection_is_empty( tt_target, fixed_0 ) )
            continue;
          if ( ! kitty::intersection_is_empty( ~tt_target, fixed_1 ) )
            continue;
          
          // 计算 c 的真值表
          TT c_required = compute_c_truthtable( tt_target, xor_mask );
          TT c_care_mask = xor_mask;
          // 构建可用 divisors 列表（排除 a, b）
          std::vector<size_t> available_divs;
          for ( size_t k = 0; k < num_divs; ++k )
          {
            if ( k != idx_a && k != idx_b )
            {
              available_divs. push_back( k );
            }
          }
                    // 尝试用 MAJ 合成 c
          if ( auto lit_c = synthesize_c_with_maj( c_required, c_care_mask, available_divs, idl ) )
          {
            ++st.num_sim_matches;
            ++st.num_div2_maj;
            ++st.num_div2_c_maj;
            auto maj_lit = idl.add_maj( lit_a_final, lit_b_final, *lit_c );
            return maj_lit;
          }
          // 尝试用 XOR3 合成 c
          if ( auto lit_c = synthesize_c_with_xor3( c_required, c_care_mask, available_divs, idl ) )
          {
            ++st.num_sim_matches;
            ++st.num_div2_maj;
            ++st.num_div2_c_xor3;
            auto maj_lit = idl.add_maj( lit_a_final, lit_b_final, *lit_c );
            return maj_lit;
          }
          

        }
      }
    }
    
    return std::nullopt;
  }

  TT compute_c_truthtable( TT const& target, TT const& xor_mask )
  {
    TT c_required( target.num_bits() );
    
    for ( uint32_t i = 0; i < target.num_bits(); ++i )
    {
      if ( kitty::get_bit( xor_mask, i ) )
      {
        // xor_mask = 1 的位：c 必须等于 target
        if ( kitty::get_bit( target, i ) )
          kitty::set_bit( c_required, i );
        else
          kitty::clear_bit( c_required, i );
      }
      else
      {
        // xor_mask = 0 的位：c 是 don't care，设为 0
        kitty:: clear_bit( c_required, i );
      }
    }
    
    return c_required;
  }

  bool match_with_care( 
    TT const& tt, 
    TT const& target, 
    TT const& care_mask )
  {
    // 只检查 care_mask = 1 的位是否匹配
    auto diff = tt ^ target;
    auto care_diff = diff & care_mask;
    
    return kitty::is_const0( care_diff );
  }

  std::optional<uint32_t> synthesize_c_with_xor3(
    TT const& c_required,
    TT const& care_mask,
    std::vector<size_t> const& available_divs,
    index_list_t& idl )
  {
    if ( available_divs.size() < 3 ) return std::nullopt;
    
    uint32_t search_limit = std::min( (uint32_t)available_divs.size(), 15u );
    
    // 枚举三个 divisors
    for ( size_t i = 0; i < search_limit; ++i )
    {
      auto idx0 = available_divs[i];
      auto const& tt0 = tts[divs[idx0]];
      uint32_t lit0 = (idx0 + 1) << 1;
      
      for ( size_t j = i + 1; j < search_limit; ++j )
      {
        auto idx1 = available_divs[j];
        auto const& tt1 = tts[divs[idx1]];
        uint32_t lit1 = (idx1 + 1) << 1;
        
        for ( size_t k = j + 1; k < search_limit; ++k )
        {
          auto idx2 = available_divs[k];
          auto const& tt2 = tts[divs[idx2]];
          uint32_t lit2 = (idx2 + 1) << 1;
          
          // XOR3
          auto tt_xor = tt0 ^ tt1 ^ tt2;
          if ( match_with_care( tt_xor, c_required, care_mask ) )
          {
            return idl.add_xor3( lit0, lit1, lit2 );
          }
          
          // XNOR3
          if ( match_with_care( ~tt_xor, c_required, care_mask ) )
          {
            return idl.add_xor3( lit0, lit1, lit2 ) | 1;
          }
        }
      }
    }
    
    return std::nullopt;
  }

  std:: optional<uint32_t> synthesize_c_with_maj(TT const& c_required,TT const& care_mask,std:: vector<size_t> const& available_divs,
    index_list_t& idl )
  {
    if ( available_divs.size() < 3 ) return std::nullopt;
    
    uint32_t max_divs = std::min( (uint32_t)available_divs.size(), 15u );
    
    // 枚举前两个
    for ( size_t i = 0; i < max_divs; ++i )
    {
      auto idx0 = available_divs[i];
      auto const& tt0 = tts[divs[idx0]];
      uint32_t lit0 = (idx0 + 1) << 1;
      
      for ( size_t j = i + 1; j < max_divs; ++j )
      {
        auto idx1 = available_divs[j];
        auto const& tt1 = tts[divs[idx1]];
        uint32_t lit1 = (idx1 + 1) << 1;
        
        // 枚举 4 种极性
        for ( uint32_t pol = 0; pol < 4; ++pol )
        {
          TT tt0_use = (pol & 1) ? ~tt0 : tt0;
          TT tt1_use = (pol & 2) ? ~tt1 : tt1;
          uint32_t lit0_use = lit0 ^ (pol & 1);
          uint32_t lit1_use = lit1 ^ ((pol >> 1) & 1);
          
          // Pairwise (只检查 care_mask 位)
          auto xor_m = tt0_use ^ tt1_use;
          auto fix_1 = tt0_use & tt1_use;
          auto fix_0 = ~(xor_m | fix_1);
          
          // 只检查 care 的位
          auto care_fix_0 = fix_0 & care_mask;
          auto care_fix_1 = fix_1 & care_mask;
          
          if ( ! kitty::intersection_is_empty( c_required, care_fix_0 ) )
            continue;
          if ( ! kitty::intersection_is_empty( ~c_required, care_fix_1 ) )
            continue;
          
          // 枚举第三个
          for ( size_t k = j + 1; k < max_divs; ++k )
          {
            auto idx2 = available_divs[k];
            auto const& tt2 = tts[divs[idx2]];
            uint32_t lit2 = (idx2 + 1) << 1;
            
            // MAJ(tt0_use, tt1_use, tt2)
            auto tt_maj_pos = fix_1 | (tt2 & xor_m);
            if ( match_with_care( tt_maj_pos, c_required, care_mask ) )
            {
              return idl.add_maj( lit0_use, lit1_use, lit2 );
            }
            
            // ~MAJ
            if ( match_with_care( ~tt_maj_pos, c_required, care_mask ) )
            {
              return idl. add_maj( lit0_use, lit1_use, lit2 ) | 1;
            }
            
            // MAJ with ~tt2
            auto tt_maj_neg = fix_1 | ((~tt2) & xor_m);
            if ( match_with_care( tt_maj_neg, c_required, care_mask ) )
            {
              return idl.add_maj( lit0_use, lit1_use, lit2 ^ 1 );
            }
            
            if ( match_with_care( ~tt_maj_neg, c_required, care_mask ) )
            {
              return idl. add_maj( lit0_use, lit1_use, lit2 ^ 1 ) | 1;
            }
          }
        }
      }
    }
    
    return std:: nullopt;
  }

private:
  struct divisor {
    uint32_t index;
    uint32_t entropy;
  };

  std::vector<divisor> sorted_divs;
  uint32_t potential_gain;
  Ntk& ntk;
  incomplete_node_map<TT, Ntk> const& tts;
  std::vector<node> const& divs;
  uint32_t num_divs;
  xmg_sim_resub_stats& st;
};

template<class Ntk, typename MffcRes = uint32_t>
class xmg_simulation_based_resub_engine
{
public:
  static constexpr bool require_leaves_and_mffc = false;
  using stats = xmg_sim_resub_stats;
  using mffc_result_t = MffcRes;

  using node = typename Ntk::node;
  using signal = typename Ntk::signal;
  using TT = kitty::partial_truth_table;

public:
  explicit xmg_simulation_based_resub_engine( Ntk& ntk, resubstitution_params const& ps, stats& st )
    : ntk( ntk )
    , ps( ps )
    , st( st )
    , tts( ntk )
    , validator( ntk, get_validator_params() )
  {
add_event = ntk.events().register_add_event( [&]( const auto& n ) {
  auto idx = ntk.node_to_index(n);
  std::cout << "add_event: node " << idx << ", tts size before: " << tts.size() << std::endl;
  
  tts.resize();
  
  std::cout << "add_event: tts size after resize: " << tts.size() << std::endl;
  
  if ( idx >= tts.size() ) {
    std::cout << "ERROR: index " << idx << " still out of bounds!" << std::endl;
    return;  // 跳过这个节点
  }
  
  call_with_stopwatch( st.time_sim, [&]() {
    std::cout << "add_event: simulating node " << idx << std::endl;
    simulate_node<Ntk>( ntk, n, tts, sim );
    std::cout << "add_event: simulation done for node " << idx << std::endl;
  } );
});
  }

  ~xmg_simulation_based_resub_engine()
  {
    if ( add_event )
    {
      ntk.events().release_add_event( add_event );
    }
  }

  void init()
  {
    sim = partial_simulator( ntk. num_pis(), 1024 );
    pattern_generation( ntk, sim );
    st.num_pats = sim.num_bits();
    simulate_nodes<Ntk>( ntk, tts, sim, true );
  }

  void update() {}

  std::optional<signal> run(
    node const& n,
    std::vector<node> const& divs,
    mffc_result_t potential_gain,
    uint32_t& last_gain )
  {
    for ( auto j = 0u; j < ps.max_trials; ++j )
    {
      check_tts( n );
      for ( auto const& d : divs )
        check_tts( d );

      uint32_t num_divs_to_use = std::min( static_cast<uint32_t>( divs.size() ), ps.max_divisors );
      auto candidate_idlist = call_with_stopwatch( st. time_functor, [&]() {
        xmg_sim_resub_functor<Ntk, TT> functor( ntk, tts, divs, num_divs_to_use, st, static_cast<uint32_t>( potential_gain ) );
        return functor( n );
      } );

      if ( !  candidate_idlist )
        return std::nullopt;

      std::vector<signal> divs_sig( divs.size() );
      std::transform( divs.begin(), divs.end(), divs_sig.begin(),
                      [&]( const node d ) { return ntk.make_signal( d ); } );

      auto valid = call_with_stopwatch( st. time_sat, [&]() {
        return validator.validate( n, divs. begin(), divs.end(), *candidate_idlist );
      } );

      if ( valid && *valid )
      {
        std::cout<<"valid!"<<std::endl;
        ++st.num_resub;
        last_gain = std::max( potential_gain - 1, 0u );

        signal out_sig;
        insert( ntk, divs_sig.begin(), divs_sig.end(), *candidate_idlist, [&]( signal const& s ) {
          out_sig = s;
        } );
        return out_sig;
      }
      else
      {
        std::cout<<"invalid!"<<std::endl;
        return std::nullopt;
        // found_cex();
        // continue;
      }
    }

    return std::nullopt;
  }

  void found_cex()
  {
    call_with_stopwatch( st. time_sim, [&]() {
      sim.add_pattern( validator.cex );
    } );

    if ( sim.num_bits() % 64 == 0 )
    {
      call_with_stopwatch( st.time_sim, [&]() {
        simulate_nodes<Ntk>( ntk, tts, sim, false );
      } );
    }
  }

  void check_tts( node const& n )
  {
    if ( tts[n].num_bits() != sim.num_bits() )
    {
      call_with_stopwatch( st. time_sim, [&]() {
        simulate_node<Ntk>( ntk, n, tts, sim );
      } );
    }
  }

private: 
  validator_params get_validator_params() const
  {
    validator_params vps;
    vps.conflict_limit = 5000;
    return vps;
  }

private:
  Ntk& ntk;
  resubstitution_params const& ps;
  stats& st;

  incomplete_node_map<TT, Ntk> tts;
  partial_simulator sim;

  circuit_validator<Ntk, bill:: solvers::bsat2, true, true, false> validator;

  std::shared_ptr<typename network_events<Ntk>::add_event_type> add_event;
};

} // namespace detail

template<class Ntk>
void xmg_sim_resubstitution( Ntk& ntk, resubstitution_params const& ps = {}, resubstitution_stats* pst = nullptr )
{
  static_assert( is_network_type_v<Ntk>, "Ntk is not a network type" );
  static_assert( std::is_same_v<typename Ntk::base_type, xmg_network>, "Only supports XMG networks" );

  using resub_view_t = fanout_view<depth_view<Ntk>>;
  depth_view<Ntk> depth_view{ ntk };
  resub_view_t resub_view{ depth_view };

  using resub_impl_t = detail::resubstitution_impl< resub_view_t, detail::xmg_simulation_based_resub_engine<resub_view_t> >;
  resubstitution_stats st;
  typename resub_impl_t::engine_st_t engine_st;
  typename resub_impl_t::collector_st_t collector_st;

  resub_impl_t p( resub_view, ps, st, engine_st, collector_st );
  p.run();

  //engine_st.report();

  if ( pst )
  {
    *pst = st;
  }
}

} // namespace mockturtle