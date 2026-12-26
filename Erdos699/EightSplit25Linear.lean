module

public import Erdos699.EightEarlyCoincident
public import Erdos699.EightSplit25PairsA
public import Erdos699.EightSplit25PairsB

/-!
# Linear estimates for the two primes in separate positions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Split25
open Slots Nine Fourteen Finset

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

theorem pair0212 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    76 * low 9 1000000 n 2 + 71 * low 9 1000000 n 5 ≤ 113999000 := by
  have hm := levels_max ((show 9 ≤ 14 by decide).trans hn14)
  simp only [Quad.LE, levels, Quad.pack] at hm
  have h0 : low 9 1000000 n 2 ≤ 1000000 := by omega
  have h1 : low 9 1000000 n 2 ≤ 963005 ∨
      76 * low 9 1000000 n 2 + 71 * low 9 1000000 n 5 ≤ 113999000 := by
    have hr := bound1837 hn hn14
    clear * - h0 hr
    omega
  rcases h1.symm with done|h1
  · exact done
  have h2 : low 9 1000000 n 2 ≤ 934577 ∨
      76 * low 9 1000000 n 2 + 71 * low 9 1000000 n 5 ≤ 113999000 := by
    have hr := bound2091 hn hn14
    clear * - h1 hr
    omega
  rcases h2.symm with done|h2
  · exact done
  have h3 : low 9 1000000 n 2 ≤ 918249 ∨
      76 * low 9 1000000 n 2 + 71 * low 9 1000000 n 5 ≤ 113999000 := by
    have hr := bound2078 hn hn14
    clear * - h2 hr
    omega
  rcases h3.symm with done|h3
  · exact done
  have h4 : low 9 1000000 n 2 ≤ 897039 ∨
      76 * low 9 1000000 n 2 + 71 * low 9 1000000 n 5 ≤ 113999000 := by
    have hr := bound1850 hn hn14
    clear * - h3 hr
    omega
  rcases h4.symm with done|h4
  · exact done
  have h5 : low 9 1000000 n 2 ≤ 883970 ∨
      76 * low 9 1000000 n 2 + 71 * low 9 1000000 n 5 ≤ 113999000 := by
    have hr := bound405 hn hn14
    clear * - h4 hr
    omega
  rcases h5.symm with done|h5
  · exact done
  have h6 : low 9 1000000 n 2 ≤ 869201 ∨
      76 * low 9 1000000 n 2 + 71 * low 9 1000000 n 5 ≤ 113999000 := by
    have hr := bound1842 hn hn14
    clear * - h5 hr
    omega
  rcases h6.symm with done|h6
  · exact done
  have h7 : low 9 1000000 n 2 ≤ 858778 ∨
      76 * low 9 1000000 n 2 + 71 * low 9 1000000 n 5 ≤ 113999000 := by
    have hr := bound2192 hn hn14
    clear * - h6 hr
    omega
  rcases h7.symm with done|h7
  · exact done
  have h8 : low 9 1000000 n 2 ≤ 851375 ∨
      76 * low 9 1000000 n 2 + 71 * low 9 1000000 n 5 ≤ 113999000 := by
    have hr := bound2019 hn hn14
    clear * - h7 hr
    omega
  rcases h8.symm with done|h8
  · exact done
  have h9 : low 9 1000000 n 2 ≤ 829859 ∨
      76 * low 9 1000000 n 2 + 71 * low 9 1000000 n 5 ≤ 113999000 := by
    have hr := bound1918 hn hn14
    clear * - h8 hr
    omega
  rcases h9.symm with done|h9
  · exact done
  have h10 : low 9 1000000 n 2 ≤ 796906 ∨
      76 * low 9 1000000 n 2 + 71 * low 9 1000000 n 5 ≤ 113999000 := by
    have hr := bound353 hn hn14
    clear * - h9 hr
    omega
  rcases h10.symm with done|h10
  · exact done
  have h11 : low 9 1000000 n 2 ≤ 741312 ∨
      76 * low 9 1000000 n 2 + 71 * low 9 1000000 n 5 ≤ 113999000 := by
    have hr := bound337 hn hn14
    clear * - h10 hr
    omega
  rcases h11.symm with done|h11
  · exact done
  have h12 : low 9 1000000 n 2 ≤ 716804 ∨
      76 * low 9 1000000 n 2 + 71 * low 9 1000000 n 5 ≤ 113999000 := by
    have hr := bound299 hn hn14
    clear * - h11 hr
    omega
  rcases h12.symm with done|h12
  · exact done
  have h13 : low 9 1000000 n 2 ≤ 701966 ∨
      76 * low 9 1000000 n 2 + 71 * low 9 1000000 n 5 ≤ 113999000 := by
    have hr := bound271 hn hn14
    clear * - h12 hr
    omega
  rcases h13.symm with done|h13
  · exact done
  have h14 : low 9 1000000 n 2 ≤ 682590 ∨
      76 * low 9 1000000 n 2 + 71 * low 9 1000000 n 5 ≤ 113999000 := by
    have hr := bound1760 hn hn14
    clear * - h13 hr
    omega
  rcases h14.symm with done|h14
  · exact done
  have h15 : low 9 1000000 n 2 ≤ 653990 ∨
      76 * low 9 1000000 n 2 + 71 * low 9 1000000 n 5 ≤ 113999000 := by
    have hr := bound1785 hn hn14
    clear * - h14 hr
    omega
  rcases h15.symm with done|h15
  · exact done
  have h16 : low 9 1000000 n 2 ≤ 623472 ∨
      76 * low 9 1000000 n 2 + 71 * low 9 1000000 n 5 ≤ 113999000 := by
    have hr := bound2235 hn hn14
    clear * - h15 hr
    omega
  rcases h16.symm with done|h16
  · exact done
  have h17 : low 9 1000000 n 2 ≤ 586833 ∨
      76 * low 9 1000000 n 2 + 71 * low 9 1000000 n 5 ≤ 113999000 := by
    have hr := bound1947 hn hn14
    clear * - h16 hr
    omega
  rcases h17.symm with done|h17
  · exact done
  have h18 : low 9 1000000 n 2 ≤ 534703 ∨
      76 * low 9 1000000 n 2 + 71 * low 9 1000000 n 5 ≤ 113999000 := by
    have hr := bound2171 hn hn14
    clear * - h17 hr
    omega
  rcases h18.symm with done|h18
  · exact done
  clear hn hn14
  omega

theorem pair1202 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    76 * low 9 1000000 n 5 + 71 * low 9 1000000 n 2 ≤ 113999000 := by
  have hm := levels_max ((show 9 ≤ 14 by decide).trans hn14)
  simp only [Quad.LE, levels, Quad.pack] at hm
  have h0 : low 9 1000000 n 5 ≤ 1000000 := by omega
  have h1 : low 9 1000000 n 5 ≤ 963186 ∨
      76 * low 9 1000000 n 5 + 71 * low 9 1000000 n 2 ≤ 113999000 := by
    have hr := bound2171 hn hn14
    clear * - h0 hr
    omega
  rcases h1.symm with done|h1
  · exact done
  have h2 : low 9 1000000 n 5 ≤ 938877 ∨
      76 * low 9 1000000 n 5 + 71 * low 9 1000000 n 2 ≤ 113999000 := by
    have hr := bound2155 hn hn14
    clear * - h1 hr
    omega
  rcases h2.symm with done|h2
  · exact done
  have h3 : low 9 1000000 n 5 ≤ 925187 ∨
      76 * low 9 1000000 n 5 + 71 * low 9 1000000 n 2 ≤ 113999000 := by
    have hr := bound1947 hn hn14
    clear * - h2 hr
    omega
  rcases h3.symm with done|h3
  · exact done
  have h4 : low 9 1000000 n 5 ≤ 916399 ∨
      76 * low 9 1000000 n 5 + 71 * low 9 1000000 n 2 ≤ 113999000 := by
    have hr := bound2035 hn hn14
    clear * - h3 hr
    omega
  rcases h4.symm with done|h4
  · exact done
  have h5 : low 9 1000000 n 5 ≤ 902535 ∨
      76 * low 9 1000000 n 5 + 71 * low 9 1000000 n 2 ≤ 113999000 := by
    have hr := bound2235 hn hn14
    clear * - h4 hr
    omega
  rcases h5.symm with done|h5
  · exact done
  have h6 : low 9 1000000 n 5 ≤ 889156 ∨
      76 * low 9 1000000 n 5 + 71 * low 9 1000000 n 2 ≤ 113999000 := by
    have hr := bound1793 hn hn14
    clear * - h5 hr
    omega
  rcases h6.symm with done|h6
  · exact done
  have h7 : low 9 1000000 n 5 ≤ 880793 ∨
      76 * low 9 1000000 n 5 + 71 * low 9 1000000 n 2 ≤ 113999000 := by
    have hr := bound259 hn hn14
    clear * - h6 hr
    omega
  rcases h7.symm with done|h7
  · exact done
  have h8 : low 9 1000000 n 5 ≤ 870314 ∨
      76 * low 9 1000000 n 5 + 71 * low 9 1000000 n 2 ≤ 113999000 := by
    have hr := bound1785 hn hn14
    clear * - h7 hr
    omega
  rcases h8.symm with done|h8
  · exact done
  have h9 : low 9 1000000 n 5 ≤ 858563 ∨
      76 * low 9 1000000 n 5 + 71 * low 9 1000000 n 2 ≤ 113999000 := by
    have hr := bound2212 hn hn14
    clear * - h8 hr
    omega
  rcases h9.symm with done|h9
  · exact done
  have h10 : low 9 1000000 n 5 ≤ 849105 ∨
      76 * low 9 1000000 n 5 + 71 * low 9 1000000 n 2 ≤ 113999000 := by
    have hr := bound2221 hn hn14
    clear * - h9 hr
    omega
  rcases h10.symm with done|h10
  · exact done
  have h11 : low 9 1000000 n 5 ≤ 837665 ∨
      76 * low 9 1000000 n 5 + 71 * low 9 1000000 n 2 ≤ 113999000 := by
    have hr := bound2032 hn hn14
    clear * - h10 hr
    omega
  rcases h11.symm with done|h11
  · exact done
  have h12 : low 9 1000000 n 5 ≤ 813186 ∨
      76 * low 9 1000000 n 5 + 71 * low 9 1000000 n 2 ≤ 113999000 := by
    have hr := bound288 hn hn14
    clear * - h11 hr
    omega
  rcases h12.symm with done|h12
  · exact done
  have h13 : low 9 1000000 n 5 ≤ 755400 ∨
      76 * low 9 1000000 n 5 + 71 * low 9 1000000 n 2 ≤ 113999000 := by
    have hr := bound1933 hn hn14
    clear * - h12 hr
    omega
  rcases h13.symm with done|h13
  · exact done
  have h14 : low 9 1000000 n 5 ≤ 712963 ∨
      76 * low 9 1000000 n 5 + 71 * low 9 1000000 n 2 ≤ 113999000 := by
    have hr := bound353 hn hn14
    clear * - h13 hr
    omega
  rcases h14.symm with done|h14
  · exact done
  have h15 : low 9 1000000 n 5 ≤ 691894 ∨
      76 * low 9 1000000 n 5 + 71 * low 9 1000000 n 2 ≤ 113999000 := by
    have hr := bound1918 hn hn14
    clear * - h14 hr
    omega
  rcases h15.symm with done|h15
  · exact done
  have h16 : low 9 1000000 n 5 ≤ 670896 ∨
      76 * low 9 1000000 n 5 + 71 * low 9 1000000 n 2 ≤ 113999000 := by
    have hr := bound2192 hn hn14
    clear * - h15 hr
    omega
  rcases h16.symm with done|h16
  · exact done
  have h17 : low 9 1000000 n 5 ≤ 638639 ∨
      76 * low 9 1000000 n 5 + 71 * low 9 1000000 n 2 ≤ 113999000 := by
    have hr := bound405 hn hn14
    clear * - h16 hr
    omega
  rcases h17.symm with done|h17
  · exact done
  have h18 : low 9 1000000 n 5 ≤ 600962 ∨
      76 * low 9 1000000 n 5 + 71 * low 9 1000000 n 2 ≤ 113999000 := by
    have hr := bound2078 hn hn14
    clear * - h17 hr
    omega
  rcases h18.symm with done|h18
  · exact done
  have h19 : low 9 1000000 n 5 ≤ 537349 ∨
      76 * low 9 1000000 n 5 + 71 * low 9 1000000 n 2 ≤ 113999000 := by
    have hr := bound2057 hn hn14
    clear * - h18 hr
    omega
  rcases h19.symm with done|h19
  · exact done
  clear hn hn14
  omega


end Erdos699.Peaks.Eight.Split25
