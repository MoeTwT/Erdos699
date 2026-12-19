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

private theorem no_33_5_1 {k : ℕ} (w : Window 33 5 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 30) (m := 33) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_33_5_3 {k : ℕ} (w : Window 33 5 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 30) (m := 33) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_33_20_2 {k : ℕ} (w : Window 33 20 2 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 30) (m := 33) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_33_20_6 {k : ℕ} (w : Window 33 20 6 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 30) (m := 33) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_33_45_3 {k : ℕ} (w : Window 33 45 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 30) (m := 33) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_33_45_9 {k : ℕ} (w : Window 33 45 9 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 30) (m := 33) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_33_13_1 {k : ℕ} (w : Window 33 13 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 30) (m := 33) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_33_13_3 {k : ℕ} (w : Window 33 13 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 30) (m := 33) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_33_21_1 {k : ℕ} (w : Window 33 21 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 30) (m := 33) (L := [1, 11, 21]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v1
  have h1 : k%10=1 := by omega
  have v2 := w.filter (s := 99) (m := 1089) (L := [71, 181, 291, 401, 511, 621, 731, 841, 951]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v2
  have h2 : k%110=71 := by omega
  have v3 := w.filter (s := 297) (m := 35937) (L := [2051, 5681, 9311, 12941, 16571, 20201, 23831, 27461, 31091]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v3
  have h3 : k%3630=2051 := by omega
  exact w.block (p := 23) (v := 17) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_33_21_3 {k : ℕ} (w : Window 33 21 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 30) (m := 33) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_33_29_1 {k : ℕ} (w : Window 33 29 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 30) (m := 33) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_33_29_3 {k : ℕ} (w : Window 33 29 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 30) (m := 33) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_33_37_1 {k : ℕ} (w : Window 33 37 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 30) (m := 33) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_33_37_3 {k : ℕ} (w : Window 33 37 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 30) (m := 33) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_33_45_1 {k : ℕ} (w : Window 33 45 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 30) (m := 33) (L := [1, 11, 21]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v1
  have h1 : k%10=1 := by omega
  have v2 := w.filter (s := 99) (m := 1089) (L := [41, 151, 261, 371, 481, 591, 701, 811, 921]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v2
  have h2 : k%110=41 := by omega
  have v3 := w.filter (s := 297) (m := 35937) (L := []) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v3

theorem reject_33 {G r d k : ℕ} (w : Window 33 (G^2*r) (G*d) k)
    (hg : 0 < G) (hr : 0 < r) (hd : d=1 ∨ d=3) (hb : 2*(G^2*r)<3*33)
    (hm : 8 ∣ r+3*33) : False := by
  have hmax : G ≤ 7 := by nlinarith only [Nat.le_mul_of_pos_right (G^2) hr,hb]
  have hp : G=1 ∧ r=5 ∨ G=2 ∧ r=5 ∨ G=3 ∧ r=5 ∨ G=1 ∧ r=13 ∨ G=1 ∧ r=21 ∨ G=1 ∧ r=29 ∨ G=1 ∧ r=37 ∨ G=1 ∧ r=45 := by
    interval_cases G <;> norm_num at hb <;> omega
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hd with rfl|rfl
  · exact no_33_5_1 w
  · exact no_33_5_3 w
  · exact no_33_20_2 w
  · exact no_33_20_6 w
  · exact no_33_45_3 w
  · exact no_33_45_9 w
  · exact no_33_13_1 w
  · exact no_33_13_3 w
  · exact no_33_21_1 w
  · exact no_33_21_3 w
  · exact no_33_29_1 w
  · exact no_33_29_3 w
  · exact no_33_37_1 w
  · exact no_33_37_3 w
  · exact no_33_45_1 w
  · exact no_33_45_3 w

private theorem no_35_7_1 {k : ℕ} (w : Window 35 7 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 35) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_35_7_3 {k : ℕ} (w : Window 35 7 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 35) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_35_28_2 {k : ℕ} (w : Window 35 28 2 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 35) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_35_28_6 {k : ℕ} (w : Window 35 28 6 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 35) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_35_15_1 {k : ℕ} (w : Window 35 15 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 35) (L := [1]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%12=1 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 35) (m := 1225) (L := []) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v2

private theorem no_35_15_3 {k : ℕ} (w : Window 35 15 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 35) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_35_23_1 {k : ℕ} (w : Window 35 23 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 35) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_35_23_3 {k : ℕ} (w : Window 35 23 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 35) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_35_31_1 {k : ℕ} (w : Window 35 31 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 35) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_35_31_3 {k : ℕ} (w : Window 35 31 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 35) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_35_39_1 {k : ℕ} (w : Window 35 39 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 35) (L := [1]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%12=1 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 35) (m := 1225) (L := [133]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%420=133 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 35) (m := 42875) (L := [13573]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%14700=13573 := List.mem_singleton.mp v3
  exact w.block (p := 11) (v := 6) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_35_39_3 {k : ℕ} (w : Window 35 39 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 35) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_35_47_1 {k : ℕ} (w : Window 35 47 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 35) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_35_47_3 {k : ℕ} (w : Window 35 47 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 35) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

theorem reject_35 {G r d k : ℕ} (w : Window 35 (G^2*r) (G*d) k)
    (hg : 0 < G) (hr : 0 < r) (hd : d=1 ∨ d=3) (hb : 2*(G^2*r)<3*35)
    (hm : 8 ∣ r+3*35) : False := by
  have hmax : G ≤ 7 := by nlinarith only [Nat.le_mul_of_pos_right (G^2) hr,hb]
  have hp : G=1 ∧ r=7 ∨ G=2 ∧ r=7 ∨ G=1 ∧ r=15 ∨ G=1 ∧ r=23 ∨ G=1 ∧ r=31 ∨ G=1 ∧ r=39 ∨ G=1 ∧ r=47 := by
    interval_cases G <;> norm_num at hb <;> omega
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hd with rfl|rfl
  · exact no_35_7_1 w
  · exact no_35_7_3 w
  · exact no_35_28_2 w
  · exact no_35_28_6 w
  · exact no_35_15_1 w
  · exact no_35_15_3 w
  · exact no_35_23_1 w
  · exact no_35_23_3 w
  · exact no_35_31_1 w
  · exact no_35_31_3 w
  · exact no_35_39_1 w
  · exact no_35_39_3 w
  · exact no_35_47_1 w
  · exact no_35_47_3 w

private theorem no_37_1_1 {k : ℕ} (w : Window 37 1 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_37_1_3 {k : ℕ} (w : Window 37 1 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_37_4_2 {k : ℕ} (w : Window 37 4 2 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_37_4_6 {k : ℕ} (w : Window 37 4 6 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_37_9_3 {k : ℕ} (w : Window 37 9 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := [11]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%36=11 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 37) (m := 1369) (L := [587]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%1332=587 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 37) (m := 50653) (L := [48539]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%49284=48539 := List.mem_singleton.mp v3
  exact w.block (p := 5) (v := 3) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_37_9_9 {k : ℕ} (w : Window 37 9 9 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := [21]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%36=21 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 37) (m := 1369) (L := [273]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%1332=273 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 37) (m := 50653) (L := [26913]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%49284=26913 := List.mem_singleton.mp v3
  exact w.block (p := 5) (v := 3) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_37_16_4 {k : ℕ} (w : Window 37 16 4 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_37_16_12 {k : ℕ} (w : Window 37 16 12 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_37_25_5 {k : ℕ} (w : Window 37 25 5 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_37_25_15 {k : ℕ} (w : Window 37 25 15 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_37_36_6 {k : ℕ} (w : Window 37 36 6 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := [10]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%36=10 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 37) (m := 1369) (L := [910]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%1332=910 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 37) (m := 50653) (L := [26218]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%49284=26218 := List.mem_singleton.mp v3
  exact w.block (p := 73) (v := 51) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_37_36_18 {k : ℕ} (w : Window 37 36 18 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := [20]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%36=20 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 37) (m := 1369) (L := [596]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%1332=596 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 37) (m := 50653) (L := [4592]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%49284=4592 := List.mem_singleton.mp v3
  exact w.block (p := 19) (v := 12) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_37_49_7 {k : ℕ} (w : Window 37 49 7 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_37_49_21 {k : ℕ} (w : Window 37 49 21 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_37_9_1 {k : ℕ} (w : Window 37 9 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := [1]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%36=1 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 37) (m := 1369) (L := [901]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%1332=901 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 37) (m := 50653) (L := [20881]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%49284=20881 := List.mem_singleton.mp v3
  exact w.block (p := 223) (v := 193) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_37_36_2 {k : ℕ} (w : Window 37 36 2 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := [0]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%36=0 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 37) (m := 1369) (L := [1224]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%1332=1224 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 37) (m := 50653) (L := [47844]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%49284=47844 := List.mem_singleton.mp v3
  exact w.block (p := 149) (v := 60) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_37_17_1 {k : ℕ} (w : Window 37 17 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_37_17_3 {k : ℕ} (w : Window 37 17 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_37_25_1 {k : ℕ} (w : Window 37 25 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_37_25_3 {k : ℕ} (w : Window 37 25 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_37_33_1 {k : ℕ} (w : Window 37 33 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := [1]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%36=1 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 37) (m := 1369) (L := [973]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%1332=973 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 37) (m := 50653) (L := [36937]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%49284=36937 := List.mem_singleton.mp v3
  exact w.block (p := 149) (v := 106) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_37_33_3 {k : ℕ} (w : Window 37 33 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := [11]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%36=11 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 37) (m := 1369) (L := [659]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%1332=659 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 37) (m := 50653) (L := [15311]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%49284=15311 := List.mem_singleton.mp v3
  exact w.block (p := 7) (v := 5) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_37_41_1 {k : ℕ} (w : Window 37 41 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_37_41_3 {k : ℕ} (w : Window 37 41 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_37_49_1 {k : ℕ} (w : Window 37 49 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_37_49_3 {k : ℕ} (w : Window 37 49 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 36) (m := 37) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

theorem reject_37 {G r d k : ℕ} (w : Window 37 (G^2*r) (G*d) k)
    (hg : 0 < G) (hr : 0 < r) (hd : d=1 ∨ d=3) (hb : 2*(G^2*r)<3*37)
    (hm : 8 ∣ r+3*37) : False := by
  have hmax : G ≤ 7 := by nlinarith only [Nat.le_mul_of_pos_right (G^2) hr,hb]
  have hp : G=1 ∧ r=1 ∨ G=2 ∧ r=1 ∨ G=3 ∧ r=1 ∨ G=4 ∧ r=1 ∨ G=5 ∧ r=1 ∨ G=6 ∧ r=1 ∨ G=7 ∧ r=1 ∨ G=1 ∧ r=9 ∨ G=2 ∧ r=9 ∨ G=1 ∧ r=17 ∨ G=1 ∧ r=25 ∨ G=1 ∧ r=33 ∨ G=1 ∧ r=41 ∨ G=1 ∧ r=49 := by
    interval_cases G <;> norm_num at hb <;> omega
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hd with rfl|rfl
  · exact no_37_1_1 w
  · exact no_37_1_3 w
  · exact no_37_4_2 w
  · exact no_37_4_6 w
  · exact no_37_9_3 w
  · exact no_37_9_9 w
  · exact no_37_16_4 w
  · exact no_37_16_12 w
  · exact no_37_25_5 w
  · exact no_37_25_15 w
  · exact no_37_36_6 w
  · exact no_37_36_18 w
  · exact no_37_49_7 w
  · exact no_37_49_21 w
  · exact no_37_9_1 w
  · exact no_37_9_3 w
  · exact no_37_36_2 w
  · exact no_37_36_6 w
  · exact no_37_17_1 w
  · exact no_37_17_3 w
  · exact no_37_25_1 w
  · exact no_37_25_3 w
  · exact no_37_33_1 w
  · exact no_37_33_3 w
  · exact no_37_41_1 w
  · exact no_37_41_3 w
  · exact no_37_49_1 w
  · exact no_37_49_3 w

private theorem no_39_3_1 {k : ℕ} (w : Window 39 3 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 39) (L := [1]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%12=1 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 39) (m := 1521) (L := [13, 169, 325]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v2
  have h2 : k%156=13 := by omega
  have v3 := w.filter (s := 117) (m := 59319) (L := []) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v3

private theorem no_39_3_3 {k : ℕ} (w : Window 39 3 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 39) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_39_12_2 {k : ℕ} (w : Window 39 12 2 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 39) (L := [0]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%12=0 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 39) (m := 1521) (L := [120, 276, 432]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v2
  have h2 : k%156=120 := by omega
  have v3 := w.filter (s := 117) (m := 59319) (L := []) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v3

private theorem no_39_12_6 {k : ℕ} (w : Window 39 12 6 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 39) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_39_27_3 {k : ℕ} (w : Window 39 27 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 39) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_39_27_9 {k : ℕ} (w : Window 39 27 9 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 39) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_39_48_4 {k : ℕ} (w : Window 39 48 4 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 39) (L := [11]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%12=11 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 39) (m := 1521) (L := [107, 263, 419]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v2
  have h2 : k%156=107 := by omega
  have v3 := w.filter (s := 117) (m := 59319) (L := []) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v3

private theorem no_39_48_12 {k : ℕ} (w : Window 39 48 12 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 39) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_39_11_1 {k : ℕ} (w : Window 39 11 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 39) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_39_11_3 {k : ℕ} (w : Window 39 11 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 39) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_39_44_2 {k : ℕ} (w : Window 39 44 2 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 39) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_39_44_6 {k : ℕ} (w : Window 39 44 6 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 39) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_39_19_1 {k : ℕ} (w : Window 39 19 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 39) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_39_19_3 {k : ℕ} (w : Window 39 19 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 39) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_39_27_1 {k : ℕ} (w : Window 39 27 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 39) (L := [1]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%12=1 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 39) (m := 1521) (L := [37, 193, 349]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v2
  have h2 : k%156=37 := by omega
  have v3 := w.filter (s := 117) (m := 59319) (L := []) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v3

private theorem no_39_35_1 {k : ℕ} (w : Window 39 35 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 39) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_39_35_3 {k : ℕ} (w : Window 39 35 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 39) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_39_43_1 {k : ℕ} (w : Window 39 43 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 39) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_39_43_3 {k : ℕ} (w : Window 39 43 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 39) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_39_51_1 {k : ℕ} (w : Window 39 51 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 39) (L := [1]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%12=1 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 39) (m := 1521) (L := [121, 277, 433]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v2
  have h2 : k%156=121 := by omega
  have v3 := w.filter (s := 117) (m := 59319) (L := []) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v3

private theorem no_39_51_3 {k : ℕ} (w : Window 39 51 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 12) (m := 39) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

theorem reject_39 {G r d k : ℕ} (w : Window 39 (G^2*r) (G*d) k)
    (hg : 0 < G) (hr : 0 < r) (hd : d=1 ∨ d=3) (hb : 2*(G^2*r)<3*39)
    (hm : 8 ∣ r+3*39) : False := by
  have hmax : G ≤ 7 := by nlinarith only [Nat.le_mul_of_pos_right (G^2) hr,hb]
  have hp : G=1 ∧ r=3 ∨ G=2 ∧ r=3 ∨ G=3 ∧ r=3 ∨ G=4 ∧ r=3 ∨ G=1 ∧ r=11 ∨ G=2 ∧ r=11 ∨ G=1 ∧ r=19 ∨ G=1 ∧ r=27 ∨ G=1 ∧ r=35 ∨ G=1 ∧ r=43 ∨ G=1 ∧ r=51 := by
    interval_cases G <;> norm_num at hb <;> omega
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hd with rfl|rfl
  · exact no_39_3_1 w
  · exact no_39_3_3 w
  · exact no_39_12_2 w
  · exact no_39_12_6 w
  · exact no_39_27_3 w
  · exact no_39_27_9 w
  · exact no_39_48_4 w
  · exact no_39_48_12 w
  · exact no_39_11_1 w
  · exact no_39_11_3 w
  · exact no_39_44_2 w
  · exact no_39_44_6 w
  · exact no_39_19_1 w
  · exact no_39_19_3 w
  · exact no_39_27_1 w
  · exact no_39_27_3 w
  · exact no_39_35_1 w
  · exact no_39_35_3 w
  · exact no_39_43_1 w
  · exact no_39_43_3 w
  · exact no_39_51_1 w
  · exact no_39_51_3 w

end Erdos699I3.Label
