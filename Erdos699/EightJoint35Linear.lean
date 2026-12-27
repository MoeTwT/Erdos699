module

public import Erdos699.EightEarlyCoincident
public import Erdos699.EightJoint35PairsA
public import Erdos699.EightJoint35PairsB

/-!
# Linear estimates for the two primes in separate positions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Joint35
open Slots Nine Fourteen Finset

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

theorem pair1201 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    63 * low 9 1000000 n 3 + 55 * low 9 1000000 n 5 ≤ 85999000 := by
  have hm := levels_max ((show 9 ≤ 14 by decide).trans hn14)
  simp only [Quad.LE, levels, Quad.pack] at hm
  have h0 : low 9 1000000 n 3 ≤ 1000000 := by omega
  have h1 : low 9 1000000 n 3 ≤ 915248 ∨
      63 * low 9 1000000 n 3 + 55 * low 9 1000000 n 5 ≤ 85999000 := by
    have hr := bound1956 hn hn14
    clear * - h0 hr
    omega
  rcases h1.symm with done|h1
  · exact done
  have h2 : low 9 1000000 n 3 ≤ 859661 ∨
      63 * low 9 1000000 n 3 + 55 * low 9 1000000 n 5 ≤ 85999000 := by
    have hr := bound1049 hn hn14
    clear * - h1 hr
    omega
  rcases h2.symm with done|h2
  · exact done
  have h3 : low 9 1000000 n 3 ≤ 820328 ∨
      63 * low 9 1000000 n 3 + 55 * low 9 1000000 n 5 ≤ 85999000 := by
    have hr := bound1004 hn hn14
    clear * - h2 hr
    omega
  rcases h3.symm with done|h3
  · exact done
  have h4 : low 9 1000000 n 3 ≤ 761445 ∨
      63 * low 9 1000000 n 3 + 55 * low 9 1000000 n 5 ≤ 85999000 := by
    have hr := bound2011 hn hn14
    clear * - h3 hr
    omega
  rcases h4.symm with done|h4
  · exact done
  have h5 : low 9 1000000 n 3 ≤ 729290 ∨
      63 * low 9 1000000 n 3 + 55 * low 9 1000000 n 5 ≤ 85999000 := by
    have hr := bound1758 hn hn14
    clear * - h4 hr
    omega
  rcases h5.symm with done|h5
  · exact done
  have h6 : low 9 1000000 n 3 ≤ 701511 ∨
      63 * low 9 1000000 n 3 + 55 * low 9 1000000 n 5 ≤ 85999000 := by
    have hr := bound906 hn hn14
    clear * - h5 hr
    omega
  rcases h6.symm with done|h6
  · exact done
  have h7 : low 9 1000000 n 3 ≤ 674741 ∨
      63 * low 9 1000000 n 3 + 55 * low 9 1000000 n 5 ≤ 85999000 := by
    have hr := bound894 hn hn14
    clear * - h6 hr
    omega
  rcases h7.symm with done|h7
  · exact done
  have h8 : low 9 1000000 n 3 ≤ 646566 ∨
      63 * low 9 1000000 n 3 + 55 * low 9 1000000 n 5 ≤ 85999000 := by
    have hr := bound2216 hn hn14
    clear * - h7 hr
    omega
  rcases h8.symm with done|h8
  · exact done
  have h9 : low 9 1000000 n 3 ≤ 635948 ∨
      63 * low 9 1000000 n 3 + 55 * low 9 1000000 n 5 ≤ 85999000 := by
    have hr := bound2209 hn hn14
    clear * - h8 hr
    omega
  rcases h9.symm with done|h9
  · exact done
  have h10 : low 9 1000000 n 3 ≤ 617264 ∨
      63 * low 9 1000000 n 3 + 55 * low 9 1000000 n 5 ≤ 85999000 := by
    have hr := bound2106 hn hn14
    clear * - h9 hr
    omega
  rcases h10.symm with done|h10
  · exact done
  have h11 : low 9 1000000 n 3 ≤ 598286 ∨
      63 * low 9 1000000 n 3 + 55 * low 9 1000000 n 5 ≤ 85999000 := by
    have hr := bound2099 hn hn14
    clear * - h10 hr
    omega
  rcases h11.symm with done|h11
  · exact done
  have h12 : low 9 1000000 n 3 ≤ 576648 ∨
      63 * low 9 1000000 n 3 + 55 * low 9 1000000 n 5 ≤ 85999000 := by
    have hr := bound2027 hn hn14
    clear * - h11 hr
    omega
  rcases h12.symm with done|h12
  · exact done
  have h13 : low 9 1000000 n 3 ≤ 564298 ∨
      63 * low 9 1000000 n 3 + 55 * low 9 1000000 n 5 ≤ 85999000 := by
    have hr := bound1939 hn hn14
    clear * - h12 hr
    omega
  rcases h13.symm with done|h13
  · exact done
  have h14 : low 9 1000000 n 3 ≤ 554240 ∨
      63 * low 9 1000000 n 3 + 55 * low 9 1000000 n 5 ≤ 85999000 := by
    have hr := bound2092 hn hn14
    clear * - h13 hr
    omega
  rcases h14.symm with done|h14
  · exact done
  have h15 : low 9 1000000 n 3 ≤ 537690 ∨
      63 * low 9 1000000 n 3 + 55 * low 9 1000000 n 5 ≤ 85999000 := by
    have hr := bound1826 hn hn14
    clear * - h14 hr
    omega
  rcases h15.symm with done|h15
  · exact done
  have h16 : low 9 1000000 n 3 ≤ 523990 ∨
      63 * low 9 1000000 n 3 + 55 * low 9 1000000 n 5 ≤ 85999000 := by
    have hr := bound2143 hn hn14
    clear * - h15 hr
    omega
  rcases h16.symm with done|h16
  · exact done
  have h17 : low 9 1000000 n 3 ≤ 513125 ∨
      63 * low 9 1000000 n 3 + 55 * low 9 1000000 n 5 ≤ 85999000 := by
    have hr := bound2230 hn hn14
    clear * - h16 hr
    omega
  rcases h17.symm with done|h17
  · exact done
  have h18 : low 9 1000000 n 3 ≤ 505211 ∨
      63 * low 9 1000000 n 3 + 55 * low 9 1000000 n 5 ≤ 85999000 := by
    have hr := bound1872 hn hn14
    clear * - h17 hr
    omega
  rcases h18.symm with done|h18
  · exact done
  have h19 : low 9 1000000 n 3 ≤ 496777 ∨
      63 * low 9 1000000 n 3 + 55 * low 9 1000000 n 5 ≤ 85999000 := by
    have hr := bound1775 hn hn14
    clear * - h18 hr
    omega
  rcases h19.symm with done|h19
  · exact done
  have h20 : low 9 1000000 n 3 ≤ 490126 ∨
      63 * low 9 1000000 n 3 + 55 * low 9 1000000 n 5 ≤ 85999000 := by
    have hr := bound2067 hn hn14
    clear * - h19 hr
    omega
  rcases h20.symm with done|h20
  · exact done
  clear hn hn14
  omega

theorem pair0210 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
  have hm := levels_max ((show 9 ≤ 14 by decide).trans hn14)
  simp only [Quad.LE, levels, Quad.pack] at hm
  have h0 : low 9 1000000 n 3 ≤ 1000000 := by omega
  have h1 : low 9 1000000 n 3 ≤ 967294 ∨
      77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
    have hr := bound1113 hn hn14
    clear * - h0 hr
    omega
  rcases h1.symm with done|h1
  · exact done
  have h2 : low 9 1000000 n 3 ≤ 915248 ∨
      77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
    have hr := bound1956 hn hn14
    clear * - h1 hr
    omega
  rcases h2.symm with done|h2
  · exact done
  have h3 : low 9 1000000 n 3 ≤ 883225 ∨
      77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
    have hr := bound1076 hn hn14
    clear * - h2 hr
    omega
  rcases h3.symm with done|h3
  · exact done
  have h4 : low 9 1000000 n 3 ≤ 842868 ∨
      77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
    have hr := bound1028 hn hn14
    clear * - h3 hr
    omega
  rcases h4.symm with done|h4
  · exact done
  have h5 : low 9 1000000 n 3 ≤ 820328 ∨
      77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
    have hr := bound1004 hn hn14
    clear * - h4 hr
    omega
  rcases h5.symm with done|h5
  · exact done
  have h6 : low 9 1000000 n 3 ≤ 799725 ∨
      77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
    have hr := bound997 hn hn14
    clear * - h5 hr
    omega
  rcases h6.symm with done|h6
  · exact done
  have h7 : low 9 1000000 n 3 ≤ 748163 ∨
      77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
    have hr := bound1864 hn hn14
    clear * - h6 hr
    omega
  rcases h7.symm with done|h7
  · exact done
  have h8 : low 9 1000000 n 3 ≤ 729290 ∨
      77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
    have hr := bound1758 hn hn14
    clear * - h7 hr
    omega
  rcases h8.symm with done|h8
  · exact done
  have h9 : low 9 1000000 n 3 ≤ 701048 ∨
      77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
    have hr := bound1751 hn hn14
    clear * - h8 hr
    omega
  rcases h9.symm with done|h9
  · exact done
  have h10 : low 9 1000000 n 3 ≤ 673994 ∨
      77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
    have hr := bound1898 hn hn14
    clear * - h9 hr
    omega
  rcases h10.symm with done|h10
  · exact done
  have h11 : low 9 1000000 n 3 ≤ 646566 ∨
      77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
    have hr := bound2216 hn hn14
    clear * - h10 hr
    omega
  rcases h11.symm with done|h11
  · exact done
  have h12 : low 9 1000000 n 3 ≤ 635948 ∨
      77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
    have hr := bound2209 hn hn14
    clear * - h11 hr
    omega
  rcases h12.symm with done|h12
  · exact done
  have h13 : low 9 1000000 n 3 ≤ 627015 ∨
      77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
    have hr := bound2135 hn hn14
    clear * - h12 hr
    omega
  rcases h13.symm with done|h13
  · exact done
  have h14 : low 9 1000000 n 3 ≤ 617264 ∨
      77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
    have hr := bound2106 hn hn14
    clear * - h13 hr
    omega
  rcases h14.symm with done|h14
  · exact done
  have h15 : low 9 1000000 n 3 ≤ 598286 ∨
      77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
    have hr := bound2099 hn hn14
    clear * - h14 hr
    omega
  rcases h15.symm with done|h15
  · exact done
  have h16 : low 9 1000000 n 3 ≤ 591106 ∨
      77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
    have hr := bound803 hn hn14
    clear * - h15 hr
    omega
  rcases h16.symm with done|h16
  · exact done
  have h17 : low 9 1000000 n 3 ≤ 576648 ∨
      77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
    have hr := bound2027 hn hn14
    clear * - h16 hr
    omega
  rcases h17.symm with done|h17
  · exact done
  have h18 : low 9 1000000 n 3 ≤ 566167 ∨
      77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
    have hr := bound1832 hn hn14
    clear * - h17 hr
    omega
  rcases h18.symm with done|h18
  · exact done
  have h19 : low 9 1000000 n 3 ≤ 554240 ∨
      77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
    have hr := bound2092 hn hn14
    clear * - h18 hr
    omega
  rcases h19.symm with done|h19
  · exact done
  have h20 : low 9 1000000 n 3 ≤ 537690 ∨
      77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
    have hr := bound1826 hn hn14
    clear * - h19 hr
    omega
  rcases h20.symm with done|h20
  · exact done
  have h21 : low 9 1000000 n 3 ≤ 523990 ∨
      77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
    have hr := bound2143 hn hn14
    clear * - h20 hr
    omega
  rcases h21.symm with done|h21
  · exact done
  have h22 : low 9 1000000 n 3 ≤ 513125 ∨
      77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
    have hr := bound2230 hn hn14
    clear * - h21 hr
    omega
  rcases h22.symm with done|h22
  · exact done
  have h23 : low 9 1000000 n 3 ≤ 505211 ∨
      77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
    have hr := bound1872 hn hn14
    clear * - h22 hr
    omega
  rcases h23.symm with done|h23
  · exact done
  have h24 : low 9 1000000 n 3 ≤ 496777 ∨
      77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
    have hr := bound1775 hn hn14
    clear * - h23 hr
    omega
  rcases h24.symm with done|h24
  · exact done
  have h25 : low 9 1000000 n 3 ≤ 490126 ∨
      77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 ≤ 102999000 := by
    have hr := bound2067 hn hn14
    clear * - h24 hr
    omega
  rcases h25.symm with done|h25
  · exact done
  clear hn hn14
  omega


end Erdos699.Peaks.Eight.Joint35
