/* also: Advanced Logic Synthesis and Optimization tool
 * Copyright (C) 2019- Ningbo University, Ningbo, China */

#pragma once
#include <mockturtle/mockturtle.hpp>
#include <mockturtle/networks/xmg.hpp>
#include <mockturtle/algorithms/partial_xmg_simulator.hpp>
#include <mockturtle/algorithms/sxmg_resub.hpp>
#include "../core/misc.hpp"
#include <chrono>

namespace alice
{

  class atest_command : public command
  {
    public:
      explicit atest_command( const environment::ptr& env ) : command( env, "Performs XMG resubsitution" )
      {
        add_option( "-k, --max_pis", max_pis, "maximum number of PIs in reconvergence-driven cut, default = 8" );
      }
      
      rules validity_rules() const
      {
        return { 
          has_store_element<xmg_network>( env ),
          {
            [this]() { return ( max_pis > 0 ); },
            "max_pis must be greater than 0"
          }
        };
      }

    protected:
      void execute()
      {
        using namespace mockturtle;
        xmg_network ntk = store<xmg_network>().current();
        
        resubstitution_params ps;
        ps.max_pis = max_pis;
        
        // 计时
        auto start = std::chrono::high_resolution_clock::now();
        xmg_sim_resubstitution( ntk, ps );
        auto end = std::chrono::high_resolution_clock::now();
        
        double total_time = std::chrono::duration<double>( end - start ).count();
        
        auto ntk1 = cleanup_dangling( ntk );
        
        std::cout << "[xmgrs] "; 
        also::print_stats( ntk1 ); 
        std::cout << fmt::format( "[i] Total resub time: {:.2f} secs\n", total_time );
        
        // const auto miter_xmg = *miter<xmg_network>( ntk1, ntk ); 
        // equivalence_checking_stats eq_st;
        // const auto result = equivalence_checking( miter_xmg, {}, &eq_st );
        // assert( result );
        // assert( *result );
        // std::cout << "Network is equivalent after resub\n";
        
        store<xmg_network>().extend(); 
        store<xmg_network>().current() = ntk1;
      }
    
    private: 
      int max_pis = 10;
  };

  ALICE_ADD_COMMAND( atest, "Rewriting" )

}