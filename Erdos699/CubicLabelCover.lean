module
public import Erdos699.CubicLabelSieve

/-!
# Complete periodic covers for the six odd middle groups below 23

Each filter uses a proven period, followed where needed by nonresidue
certificates. Only the exceptional class for 15 uses a Lucas obstruction.
-/

@[expose] public section
namespace Erdos699I3.Label
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

private theorem no_11_7_1 {k : ℕ} (w : Window 11 7 1 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 10) (m := 11) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_11_7_3 {k : ℕ} (w : Window 11 7 3 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 10) (m := 11) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_11_15_1 {k : ℕ} (w : Window 11 15 1 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 10) (m := 11) (L := [1]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%10=1 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 11) (m := 121) (L := [41]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%110=41 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 11) (m := 1331) (L := [1031]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%1210=1031 := List.mem_singleton.mp v3
  exact w.block (p := 89) (v := 24) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_11_15_3 {k : ℕ} (w : Window 11 15 3 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 10) (m := 11) (L := [3]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%10=3 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 11) (m := 121) (L := [63]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%110=63 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 11) (m := 1331) (L := [393]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%1210=393 := List.mem_singleton.mp v3
  exact w.block (p := 23) (v := 17) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem reject_11 {G r d k : ℕ} (w : Window 11 (G^2*r) (G*d) k)
    (hg : 0 < G) (hr : 0 < r) (hd : d=1 ∨ d=3) (hb : 2*(G^2*r)<3*11)
    (hm : 8 ∣ r+3*11) : False := by
  have hg5 : G ≤ 5 := by nlinarith only [Nat.le_mul_of_pos_right (G^2) hr,hb]
  have hp : G=1 ∧ r=7 ∨ G=1 ∧ r=15 := by
    interval_cases G <;> norm_num at hb <;> omega
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hd with rfl|rfl
  · exact no_11_7_1 w
  · exact no_11_7_3 w
  · exact no_11_15_1 w
  · exact no_11_15_3 w

private theorem no_13_1_1 {k : ℕ} (w : Window 13 1 1 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 13) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_13_1_3 {k : ℕ} (w : Window 13 1 3 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 13) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_13_4_2 {k : ℕ} (w : Window 13 4 2 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 13) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_13_4_6 {k : ℕ} (w : Window 13 4 6 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 13) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_13_9_3 {k : ℕ} (w : Window 13 9 3 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 13) (L := [9]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%12=9 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 13) (m := 169) (L := [69]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%156=69 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 13) (m := 2197) (L := [69]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%2028=69 := List.mem_singleton.mp v3
  rcases (show k%6084=69 ∨ k%6084=2097 ∨ k%6084=4125 by omega) with h4|h4|h4
  · exact w.block (p := 73) (v := 45) h4 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 73) (v := 21) h4 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 73) (v := 29) h4 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_13_9_9 {k : ℕ} (w : Window 13 9 9 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 13) (L := [5]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%12=5 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 13) (m := 169) (L := [101]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%156=101 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 13) (m := 2197) (L := [101]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%2028=101 := List.mem_singleton.mp v3
  exact w.block (p := 53) (v := 35) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_13_16_4 {k : ℕ} (w : Window 13 16 4 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 13) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_13_16_12 {k : ℕ} (w : Window 13 16 12 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 13) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_13_9_1 {k : ℕ} (w : Window 13 9 1 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 13) (L := [1]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%12=1 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 13) (m := 169) (L := [37]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%156=37 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 13) (m := 2197) (L := [37]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%2028=37 := List.mem_singleton.mp v3
  exact w.block (p := 53) (v := 51) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_13_17_1 {k : ℕ} (w : Window 13 17 1 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 13) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_13_17_3 {k : ℕ} (w : Window 13 17 3 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 13) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem reject_13 {G r d k : ℕ} (w : Window 13 (G^2*r) (G*d) k)
    (hg : 0 < G) (hr : 0 < r) (hd : d=1 ∨ d=3) (hb : 2*(G^2*r)<3*13)
    (hm : 8 ∣ r+3*13) : False := by
  have hg5 : G ≤ 5 := by nlinarith only [Nat.le_mul_of_pos_right (G^2) hr,hb]
  have hp : G=1 ∧ r=1 ∨ G=2 ∧ r=1 ∨ G=3 ∧ r=1 ∨ G=4 ∧ r=1 ∨ G=1 ∧ r=9 ∨ G=1 ∧ r=17 := by
    interval_cases G <;> norm_num at hb <;> omega
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hd with rfl|rfl
  · exact no_13_1_1 w
  · exact no_13_1_3 w
  · exact no_13_4_2 w
  · exact no_13_4_6 w
  · exact no_13_9_3 w
  · exact no_13_9_9 w
  · exact no_13_16_4 w
  · exact no_13_16_12 w
  · exact no_13_9_1 w
  · exact no_13_9_3 w
  · exact no_13_17_1 w
  · exact no_13_17_3 w

private theorem no_15_3_1 {k : ℕ} (w : Window 15 3 1 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 2700) (m := 3375) (L := [5, 305, 605, 905, 1205, 1505, 1805, 2105, 2405]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v1
  have h3 : k%300=5 := by omega
  rcases (show k%900=5 ∨ k%900=305 ∨ k%900=605 by omega) with h4|h4|h4
  · rcases (show k%4500=5 ∨ k%4500=905 ∨ k%4500=1805 ∨ k%4500=2705 ∨ k%4500=3605 by omega) with h5|h5|h5|h5|h5
    · rcases (show k%22500=5 ∨ k%22500=4505 ∨ k%22500=9005 ∨ k%22500=13505 ∨ k%22500=18005 by omega) with h6|h6|h6|h6|h6
      · apply w.special rfl rfl
        have hn := cycle_pow (by decide +kernel : 2^22500 ≡ 1 [MOD 3125]) k
        rw [h6] at hn
        simpa using hn
      · exact w.block (p := 22501) (v := 13712) h6 (Sieve.trial_sound (by decide +kernel))
          (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
      · exact w.block (p := 22501) (v := 14234) h6 (Sieve.trial_sound (by decide +kernel))
          (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
      · exact w.block (p := 33751) (v := 21020) h6 (Sieve.trial_sound (by decide +kernel))
          (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
      · rcases (show k%45000=18005 ∨ k%45000=40505 by omega) with h7|h7
        · exact w.block (p := 160001) (v := 13034) h7 (Sieve.trial_sound (by decide +kernel))
            (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
        · exact w.block (p := 160001) (v := 60388) h7 (Sieve.trial_sound (by decide +kernel))
            (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
    · exact w.block (p := 11251) (v := 1915) h5 (Sieve.trial_sound (by decide +kernel))
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
    · exact w.block (p := 751) (v := 506) h5 (Sieve.trial_sound (by decide +kernel))
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
    · exact w.block (p := 2251) (v := 1810) h5 (Sieve.trial_sound (by decide +kernel))
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
    · exact w.block (p := 2251) (v := 550) h5 (Sieve.trial_sound (by decide +kernel))
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 19) (v := 14) h4 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 19) (v := 18) h4 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_15_3_3 {k : ℕ} (w : Window 15 3 3 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 15) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_15_12_2 {k : ℕ} (w : Window 15 12 2 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 2700) (m := 3375) (L := [16, 316, 616, 916, 1216, 1516, 1816, 2116, 2416]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v1
  have h3 : k%300=16 := by omega
  exact w.block (p := 7) (v := 6) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_15_12_6 {k : ℕ} (w : Window 15 12 6 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 15) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_15_11_1 {k : ℕ} (w : Window 15 11 1 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 15) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_15_11_3 {k : ℕ} (w : Window 15 11 3 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 15) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_15_19_1 {k : ℕ} (w : Window 15 19 1 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 15) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_15_19_3 {k : ℕ} (w : Window 15 19 3 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 15) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem reject_15 {G r d k : ℕ} (w : Window 15 (G^2*r) (G*d) k)
    (hg : 0 < G) (hr : 0 < r) (hd : d=1 ∨ d=3) (hb : 2*(G^2*r)<3*15)
    (hm : 8 ∣ r+3*15) : False := by
  have hg5 : G ≤ 5 := by nlinarith only [Nat.le_mul_of_pos_right (G^2) hr,hb]
  have hp : G=1 ∧ r=3 ∨ G=2 ∧ r=3 ∨ G=1 ∧ r=11 ∨ G=1 ∧ r=19 := by
    interval_cases G <;> norm_num at hb <;> omega
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hd with rfl|rfl
  · exact no_15_3_1 w
  · exact no_15_3_3 w
  · exact no_15_12_2 w
  · exact no_15_12_6 w
  · exact no_15_11_1 w
  · exact no_15_11_3 w
  · exact no_15_19_1 w
  · exact no_15_19_3 w

private theorem no_17_5_1 {k : ℕ} (w : Window 17 5 1 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 8) (m := 17) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_17_5_3 {k : ℕ} (w : Window 17 5 3 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 8) (m := 17) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_17_20_2 {k : ℕ} (w : Window 17 20 2 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 8) (m := 17) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_17_20_6 {k : ℕ} (w : Window 17 20 6 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 8) (m := 17) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_17_13_1 {k : ℕ} (w : Window 17 13 1 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 8) (m := 17) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_17_13_3 {k : ℕ} (w : Window 17 13 3 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 8) (m := 17) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_17_21_1 {k : ℕ} (w : Window 17 21 1 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 8) (m := 17) (L := [1]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%8=1 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 17) (m := 289) (L := [49]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%136=49 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 17) (m := 4913) (L := [1681]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%2312=1681 := List.mem_singleton.mp v3
  exact w.block (p := 79187) (v := 74832) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_17_21_3 {k : ℕ} (w : Window 17 21 3 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 8) (m := 17) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem reject_17 {G r d k : ℕ} (w : Window 17 (G^2*r) (G*d) k)
    (hg : 0 < G) (hr : 0 < r) (hd : d=1 ∨ d=3) (hb : 2*(G^2*r)<3*17)
    (hm : 8 ∣ r+3*17) : False := by
  have hg5 : G ≤ 5 := by nlinarith only [Nat.le_mul_of_pos_right (G^2) hr,hb]
  have hp : G=1 ∧ r=5 ∨ G=2 ∧ r=5 ∨ G=1 ∧ r=13 ∨ G=1 ∧ r=21 := by
    interval_cases G <;> norm_num at hb <;> omega
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hd with rfl|rfl
  · exact no_17_5_1 w
  · exact no_17_5_3 w
  · exact no_17_20_2 w
  · exact no_17_20_6 w
  · exact no_17_13_1 w
  · exact no_17_13_3 w
  · exact no_17_21_1 w
  · exact no_17_21_3 w

private theorem no_19_7_1 {k : ℕ} (w : Window 19 7 1 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 18) (m := 19) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_19_7_3 {k : ℕ} (w : Window 19 7 3 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 18) (m := 19) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_19_28_2 {k : ℕ} (w : Window 19 28 2 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 18) (m := 19) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_19_28_6 {k : ℕ} (w : Window 19 28 6 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 18) (m := 19) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_19_15_1 {k : ℕ} (w : Window 19 15 1 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 18) (m := 19) (L := [1]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%18=1 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 19) (m := 361) (L := [253]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%342=253 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 19) (m := 6859) (L := [1621]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%6498=1621 := List.mem_singleton.mp v3
  exact w.block (p := 571) (v := 412) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_19_15_3 {k : ℕ} (w : Window 19 15 3 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 18) (m := 19) (L := [6]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%18=6 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 19) (m := 361) (L := [114]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%342=114 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 19) (m := 6859) (L := [1482]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%6498=1482 := List.mem_singleton.mp v3
  exact w.block (p := 7) (v := 5) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_19_23_1 {k : ℕ} (w : Window 19 23 1 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 18) (m := 19) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_19_23_3 {k : ℕ} (w : Window 19 23 3 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 18) (m := 19) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem reject_19 {G r d k : ℕ} (w : Window 19 (G^2*r) (G*d) k)
    (hg : 0 < G) (hr : 0 < r) (hd : d=1 ∨ d=3) (hb : 2*(G^2*r)<3*19)
    (hm : 8 ∣ r+3*19) : False := by
  have hg5 : G ≤ 5 := by nlinarith only [Nat.le_mul_of_pos_right (G^2) hr,hb]
  have hp : G=1 ∧ r=7 ∨ G=2 ∧ r=7 ∨ G=1 ∧ r=15 ∨ G=1 ∧ r=23 := by
    interval_cases G <;> norm_num at hb <;> omega
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hd with rfl|rfl
  · exact no_19_7_1 w
  · exact no_19_7_3 w
  · exact no_19_28_2 w
  · exact no_19_28_6 w
  · exact no_19_15_1 w
  · exact no_19_15_3 w
  · exact no_19_23_1 w
  · exact no_19_23_3 w

private theorem no_21_1_1 {k : ℕ} (w : Window 21 1 1 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 6) (m := 21) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_21_1_3 {k : ℕ} (w : Window 21 1 3 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 6) (m := 21) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_21_4_2 {k : ℕ} (w : Window 21 4 2 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 6) (m := 21) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_21_4_6 {k : ℕ} (w : Window 21 4 6 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 6) (m := 21) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_21_9_3 {k : ℕ} (w : Window 21 9 3 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 6) (m := 21) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_21_9_9 {k : ℕ} (w : Window 21 9 9 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 6) (m := 21) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_21_16_4 {k : ℕ} (w : Window 21 16 4 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 6) (m := 21) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_21_16_12 {k : ℕ} (w : Window 21 16 12 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 6) (m := 21) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_21_25_5 {k : ℕ} (w : Window 21 25 5 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 6) (m := 21) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_21_25_15 {k : ℕ} (w : Window 21 25 15 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 6) (m := 21) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_21_9_1 {k : ℕ} (w : Window 21 9 1 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 6) (m := 21) (L := [1]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%6=1 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 441) (m := 9261) (L := []) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v2

private theorem no_21_17_1 {k : ℕ} (w : Window 21 17 1 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 6) (m := 21) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_21_17_3 {k : ℕ} (w : Window 21 17 3 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 6) (m := 21) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_21_25_1 {k : ℕ} (w : Window 21 25 1 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 6) (m := 21) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_21_25_3 {k : ℕ} (w : Window 21 25 3 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 6) (m := 21) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem reject_21 {G r d k : ℕ} (w : Window 21 (G^2*r) (G*d) k)
    (hg : 0 < G) (hr : 0 < r) (hd : d=1 ∨ d=3) (hb : 2*(G^2*r)<3*21)
    (hm : 8 ∣ r+3*21) : False := by
  have hg5 : G ≤ 5 := by nlinarith only [Nat.le_mul_of_pos_right (G^2) hr,hb]
  have hp : G=1 ∧ r=1 ∨ G=2 ∧ r=1 ∨ G=3 ∧ r=1 ∨ G=4 ∧ r=1 ∨ G=5 ∧ r=1 ∨ G=1 ∧ r=9 ∨ G=1 ∧ r=17 ∨ G=1 ∧ r=25 := by
    interval_cases G <;> norm_num at hb <;> omega
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hd with rfl|rfl
  · exact no_21_1_1 w
  · exact no_21_1_3 w
  · exact no_21_4_2 w
  · exact no_21_4_6 w
  · exact no_21_9_3 w
  · exact no_21_9_9 w
  · exact no_21_16_4 w
  · exact no_21_16_12 w
  · exact no_21_25_5 w
  · exact no_21_25_15 w
  · exact no_21_9_1 w
  · exact no_21_9_3 w
  · exact no_21_17_1 w
  · exact no_21_17_3 w
  · exact no_21_25_1 w
  · exact no_21_25_3 w

theorem reject {B G r d k : ℕ} (w : Window B (G^2*r) (G*d) k)
    (hg : 0 < G) (hr : 0 < r) (hd : d=1 ∨ d=3) (hb : 2*(G^2*r)<3*B)
    (hm : 8 ∣ r+3*B) (hl : 11 ≤ B) (ho : B%2=1) : 23 ≤ B := by
  by_contra! h
  rcases (show B=11 ∨ B=13 ∨ B=15 ∨ B=17 ∨ B=19 ∨ B=21 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl
  · exact reject_11 w hg hr hd hb hm
  · exact reject_13 w hg hr hd hb hm
  · exact reject_15 w hg hr hd hb hm
  · exact reject_17 w hg hr hd hb hm
  · exact reject_19 w hg hr hd hb hm
  · exact reject_21 w hg hr hd hb hm

end Erdos699I3.Label

namespace Erdos699I3

theorem i3_middle_twenty_three {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    23 ≤ ((n-2)/2).gcd (j-1) := by
  obtain ⟨-,A,r,-,hr,hA,-,he,hb,hm,h3,-⟩ := i3_middle_group hj hjn hg
  obtain ⟨k,d,_,_,hd,hn,-⟩ := i3_hessian_profile hj hjn hg
  have h4 := (i3_constraints hj hjn hg).1
  have ho := Nat.odd_iff.mp (Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega : (n-2)/2%2=1))
    (Nat.gcd_dvd_left _ (j-1)))
  have w := Label.window hj hjn hg hn hA (Nat.gcd_dvd_right _ _) he hb h3
  exact Label.reject w (Nat.gcd_pos_of_pos_left _ (by omega)) hr hd hb hm
    (i3_middle_eleven hj hjn hg) ho

end Erdos699I3
