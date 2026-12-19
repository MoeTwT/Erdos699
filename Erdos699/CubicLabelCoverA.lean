module
public import Erdos699.CubicLabelExtra

/-!
# Periodic exclusions for additional middle groups

The modulus and prime for each residue are checked by the kernel.
Every period applies to all nonnegative exponents.
-/

@[expose] public section
namespace Erdos699I3.Label
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private theorem no_23_3_1 {k : ℕ} (w : Window 23 3 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 22) (m := 23) (L := [1, 12]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v1
  have h1 : k%11=1 := by omega
  have v2 := w.filter (s := 46) (m := 529) (L := [166, 419]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v2
  have h2 : k%253=166 := by omega
  have v3 := w.filter (s := 46) (m := 12167) (L := [5226, 11045]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v3
  have h3 : k%5819=5226 := by omega
  exact w.block (p := 47) (v := 5) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_23_3_3 {k : ℕ} (w : Window 23 3 3 k)
    (e : Extra 23 3 3 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 22) (m := 23) (L := [4, 15]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v1
  have h1 : k%11=4 := by omega
  have v2 := w.filter (s := 46) (m := 529) (L := [4, 257]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v2
  have h2 : k%253=4 := by omega
  have v3 := w.filter (s := 46) (m := 12167) (L := [4, 5823]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v3
  have h3 : k%5819=4 := by omega
  have h4 : k%133837=87289 := e.digit (s := 23) (by decide) h3
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  rcases (show k%535348=87289 ∨ k%535348=221126 ∨ k%535348=354963 ∨ k%535348=488800 by omega) with h5|h5|h5|h5
  · exact w.block (p := 535349) (v := 524881) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 535349) (v := 48012) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 730021) (v := 407049) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 535349) (v := 372570) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_23_12_2 {k : ℕ} (w : Window 23 12 2 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 22) (m := 23) (L := [0, 11]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v1
  have h1 : k%11=0 := by omega
  have v2 := w.filter (s := 46) (m := 529) (L := [231, 484]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v2
  have h2 : k%253=231 := by omega
  have v3 := w.filter (s := 46) (m := 12167) (L := [4026, 9845]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v3
  have h3 : k%5819=4026 := by omega
  rcases (show k%23276=4026 ∨ k%23276=9845 ∨ k%23276=15664 ∨ k%23276=21483 by omega) with h5|h5|h5|h5
  · exact w.block (p := 1013) (v := 458) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 1013) (v := 395) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 1013) (v := 936) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 1013) (v := 158) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_23_12_6 {k : ℕ} (w : Window 23 12 6 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 22) (m := 23) (L := [3, 14]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v1
  have h1 : k%11=3 := by omega
  have v2 := w.filter (s := 46) (m := 529) (L := [69, 322]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v2
  have h2 : k%253=69 := by omega
  have v3 := w.filter (s := 46) (m := 12167) (L := [4623, 10442]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v3
  have h3 : k%5819=4623 := by omega
  rcases (show k%23276=4623 ∨ k%23276=10442 ∨ k%23276=16261 ∨ k%23276=22080 by omega) with h5|h5|h5|h5
  · exact w.block (p := 5) (v := 2) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 277) (v := 269) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 277) (v := 31) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 277) (v := 53) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_23_27_3 {k : ℕ} (w : Window 23 27 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 22) (m := 23) (L := [4, 15]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v1
  have h1 : k%11=4 := by omega
  have v2 := w.filter (s := 46) (m := 529) (L := [26, 279]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v2
  have h2 : k%253=26 := by omega
  have v3 := w.filter (s := 46) (m := 12167) (L := [1797, 7616]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v3
  have h3 : k%5819=1797 := by omega
  exact w.block (p := 47) (v := 29) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_23_27_9 {k : ℕ} (w : Window 23 27 9 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 22) (m := 23) (L := [7, 18]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v1
  have h1 : k%11=7 := by omega
  have v2 := w.filter (s := 46) (m := 529) (L := [117, 370]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v2
  have h2 : k%253=117 := by omega
  have v3 := w.filter (s := 46) (m := 12167) (L := [2394, 8213]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v3
  have h3 : k%5819=2394 := by omega
  rcases (show k%11638=2394 ∨ k%11638=8213 by omega) with h5|h5
  · exact w.block (p := 17987) (v := 12219) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 4049) (v := 1497) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_23_11_1 {k : ℕ} (w : Window 23 11 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 22) (m := 23) (L := [12]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%22=12 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 23) (m := 529) (L := [276]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%506=276 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 23) (m := 12167) (L := [5842]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%11638=5842 := List.mem_singleton.mp v3
  exact w.block (p := 683) (v := 145) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_23_11_3 {k : ℕ} (w : Window 23 11 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 22) (m := 23) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_23_19_1 {k : ℕ} (w : Window 23 19 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 22) (m := 23) (L := [12]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%22=12 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 23) (m := 529) (L := [320]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%506=320 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 23) (m := 12167) (L := [9428]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%11638=9428 := List.mem_singleton.mp v3
  rcases (show k%23276=9428 ∨ k%23276=21066 by omega) with h5|h5
  · exact w.block (p := 397) (v := 299) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 397) (v := 288) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_23_19_3 {k : ℕ} (w : Window 23 19 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 22) (m := 23) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_23_27_1 {k : ℕ} (w : Window 23 27 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 22) (m := 23) (L := [1, 12]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v1
  have h1 : k%11=1 := by omega
  have v2 := w.filter (s := 46) (m := 529) (L := [188, 441]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v2
  have h2 : k%253=188 := by omega
  have v3 := w.filter (s := 46) (m := 12167) (L := [1200, 7019]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v3
  have h3 : k%5819=1200 := by omega
  rcases (show k%23276=1200 ∨ k%23276=7019 ∨ k%23276=12838 ∨ k%23276=18657 by omega) with h5|h5|h5|h5
  · exact w.block (p := 683) (v := 286) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 1657) (v := 1050) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 1657) (v := 781) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 1657) (v := 936) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

theorem reject_23 {G r d k : ℕ} (w : Window 23 (G^2*r) (G*d) k)
    (e : Extra 23 (G^2*r) (G*d) k)
    (hg : 0 < G) (hr : 0 < r) (hd : d=1 ∨ d=3) (hb : 2*(G^2*r)<3*23)
    (hm : 8 ∣ r+3*23) : False := by
  have hmax : G ≤ 5 := by nlinarith only [Nat.le_mul_of_pos_right (G^2) hr,hb]
  have hp : G=1 ∧ r=3 ∨ G=2 ∧ r=3 ∨ G=3 ∧ r=3 ∨ G=1 ∧ r=11 ∨ G=1 ∧ r=19 ∨ G=1 ∧ r=27 := by
    interval_cases G <;> norm_num at hb <;> omega
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hd with rfl|rfl
  · exact no_23_3_1 w
  · exact no_23_3_3 w e
  · exact no_23_12_2 w
  · exact no_23_12_6 w
  · exact no_23_27_3 w
  · exact no_23_27_9 w
  · exact no_23_11_1 w
  · exact no_23_11_3 w
  · exact no_23_19_1 w
  · exact no_23_19_3 w
  · exact no_23_27_1 w
  · exact no_23_27_3 w

private theorem no_25_5_1 {k : ℕ} (w : Window 25 5 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 20) (m := 25) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_25_5_3 {k : ℕ} (w : Window 25 5 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 20) (m := 25) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_25_20_2 {k : ℕ} (w : Window 25 20 2 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 20) (m := 25) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_25_20_6 {k : ℕ} (w : Window 25 20 6 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 20) (m := 25) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_25_13_1 {k : ℕ} (w : Window 25 13 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 20) (m := 25) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_25_13_3 {k : ℕ} (w : Window 25 13 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 20) (m := 25) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_25_21_1 {k : ℕ} (w : Window 25 21 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 20) (m := 25) (L := [1]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%20=1 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 25) (m := 625) (L := [21]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%500=21 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 25) (m := 15625) (L := [3021]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%12500=3021 := List.mem_singleton.mp v3
  exact w.block (p := 101) (v := 57) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_25_21_3 {k : ℕ} (w : Window 25 21 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 20) (m := 25) (L := [14]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%20=14 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 25) (m := 625) (L := [414]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%500=414 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 25) (m := 15625) (L := [7414]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%12500=7414 := List.mem_singleton.mp v3
  exact w.block (p := 11) (v := 7) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_25_29_1 {k : ℕ} (w : Window 25 29 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 20) (m := 25) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_25_29_3 {k : ℕ} (w : Window 25 29 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 20) (m := 25) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_25_37_1 {k : ℕ} (w : Window 25 37 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 20) (m := 25) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_25_37_3 {k : ℕ} (w : Window 25 37 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 20) (m := 25) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

theorem reject_25 {G r d k : ℕ} (w : Window 25 (G^2*r) (G*d) k)
    (hg : 0 < G) (hr : 0 < r) (hd : d=1 ∨ d=3) (hb : 2*(G^2*r)<3*25)
    (hm : 8 ∣ r+3*25) : False := by
  have hmax : G ≤ 6 := by nlinarith only [Nat.le_mul_of_pos_right (G^2) hr,hb]
  have hp : G=1 ∧ r=5 ∨ G=2 ∧ r=5 ∨ G=1 ∧ r=13 ∨ G=1 ∧ r=21 ∨ G=1 ∧ r=29 ∨ G=1 ∧ r=37 := by
    interval_cases G <;> norm_num at hb <;> omega
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hd with rfl|rfl
  · exact no_25_5_1 w
  · exact no_25_5_3 w
  · exact no_25_20_2 w
  · exact no_25_20_6 w
  · exact no_25_13_1 w
  · exact no_25_13_3 w
  · exact no_25_21_1 w
  · exact no_25_21_3 w
  · exact no_25_29_1 w
  · exact no_25_29_3 w
  · exact no_25_37_1 w
  · exact no_25_37_3 w

private theorem no_27_7_1 {k : ℕ} (w : Window 27 7 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 54) (m := 27) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_27_7_3 {k : ℕ} (w : Window 27 7 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 54) (m := 27) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_27_28_2 {k : ℕ} (w : Window 27 28 2 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 54) (m := 27) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_27_28_6 {k : ℕ} (w : Window 27 28 6 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 54) (m := 27) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_27_15_1 {k : ℕ} (w : Window 27 15 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 54) (m := 27) (L := [1, 19, 37]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v1
  have h1 : k%18=1 := by omega
  have v2 := w.filter (s := 81) (m := 729) (L := [145, 307, 469, 631, 793, 955, 1117, 1279, 1441]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v2
  have h2 : k%162=145 := by omega
  have v3 := w.filter (s := 243) (m := 19683) (L := [1927, 6301, 10675, 15049, 19423, 23797, 28171, 32545, 36919]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v3
  have h3 : k%4374=1927 := by omega
  exact w.block (p := 163) (v := 23) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_27_15_3 {k : ℕ} (w : Window 27 15 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 54) (m := 27) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_27_23_1 {k : ℕ} (w : Window 27 23 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 54) (m := 27) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_27_23_3 {k : ℕ} (w : Window 27 23 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 54) (m := 27) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_27_31_1 {k : ℕ} (w : Window 27 31 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 54) (m := 27) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_27_31_3 {k : ℕ} (w : Window 27 31 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 54) (m := 27) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_27_39_1 {k : ℕ} (w : Window 27 39 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 54) (m := 27) (L := [1, 19, 37]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v1
  have h1 : k%18=1 := by omega
  have v2 := w.filter (s := 81) (m := 729) (L := [19, 181, 343, 505, 667, 829, 991, 1153, 1315]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v2
  have h2 : k%162=19 := by omega
  have v3 := w.filter (s := 243) (m := 19683) (L := [4069, 8443, 12817, 17191, 21565, 25939, 30313, 34687, 39061]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v3
  have h3 : k%4374=4069 := by omega
  exact w.block (p := 487) (v := 17) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_27_39_3 {k : ℕ} (w : Window 27 39 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 54) (m := 27) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

theorem reject_27 {G r d k : ℕ} (w : Window 27 (G^2*r) (G*d) k)
    (hg : 0 < G) (hr : 0 < r) (hd : d=1 ∨ d=3) (hb : 2*(G^2*r)<3*27)
    (hm : 8 ∣ r+3*27) : False := by
  have hmax : G ≤ 6 := by nlinarith only [Nat.le_mul_of_pos_right (G^2) hr,hb]
  have hp : G=1 ∧ r=7 ∨ G=2 ∧ r=7 ∨ G=1 ∧ r=15 ∨ G=1 ∧ r=23 ∨ G=1 ∧ r=31 ∨ G=1 ∧ r=39 := by
    interval_cases G <;> norm_num at hb <;> omega
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hd with rfl|rfl
  · exact no_27_7_1 w
  · exact no_27_7_3 w
  · exact no_27_28_2 w
  · exact no_27_28_6 w
  · exact no_27_15_1 w
  · exact no_27_15_3 w
  · exact no_27_23_1 w
  · exact no_27_23_3 w
  · exact no_27_31_1 w
  · exact no_27_31_3 w
  · exact no_27_39_1 w
  · exact no_27_39_3 w

end Erdos699I3.Label
