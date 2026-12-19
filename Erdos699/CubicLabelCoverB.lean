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

private theorem no_29_1_1 {k : ℕ} (w : Window 29 1 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 28) (m := 29) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_29_1_3 {k : ℕ} (w : Window 29 1 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 28) (m := 29) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_29_4_2 {k : ℕ} (w : Window 29 4 2 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 28) (m := 29) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_29_4_6 {k : ℕ} (w : Window 29 4 6 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 28) (m := 29) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_29_9_3 {k : ℕ} (w : Window 29 9 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 28) (m := 29) (L := [24]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%28=24 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 29) (m := 841) (L := [556]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%812=556 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 29) (m := 24389) (L := [22480]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%23548=22480 := List.mem_singleton.mp v3
  exact w.block (p := 59) (v := 39) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_29_9_9 {k : ℕ} (w : Window 29 9 9 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 28) (m := 29) (L := [19]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%28=19 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 29) (m := 841) (L := [19]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%812=19 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 29) (m := 24389) (L := [21943]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%23548=21943 := List.mem_singleton.mp v3
  rcases (show k%70644=21943 ∨ k%70644=45491 ∨ k%70644=69039 by omega) with h5|h5|h5
  · exact w.block (p := 13) (v := 5) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 13) (v := 5) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 13) (v := 6) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_29_16_4 {k : ℕ} (w : Window 29 16 4 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 28) (m := 29) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_29_16_12 {k : ℕ} (w : Window 29 16 12 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 28) (m := 29) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_29_25_5 {k : ℕ} (w : Window 29 25 5 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 28) (m := 29) (L := [7]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%28=7 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 29) (m := 841) (L := [287]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%812=287 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 29) (m := 24389) (L := [4347]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%23548=4347 := List.mem_singleton.mp v3
  exact w.block (p := 43) (v := 32) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_29_25_15 {k : ℕ} (w : Window 29 25 15 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 28) (m := 29) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_29_36_6 {k : ℕ} (w : Window 29 36 6 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 28) (m := 29) (L := [23]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%28=23 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 29) (m := 841) (L := [751]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%812=751 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 29) (m := 24389) (L := [3999]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%23548=3999 := List.mem_singleton.mp v3
  exact w.block (p := 5) (v := 3) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_29_36_18 {k : ℕ} (w : Window 29 36 18 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 28) (m := 29) (L := [18]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%28=18 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 29) (m := 841) (L := [214]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%812=214 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 29) (m := 24389) (L := [3462]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%23548=3462 := List.mem_singleton.mp v3
  exact w.block (p := 113) (v := 65) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_29_9_1 {k : ℕ} (w : Window 29 9 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 28) (m := 29) (L := [1]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%28=1 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 29) (m := 841) (L := [281]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%812=281 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 29) (m := 24389) (L := [23017]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%23548=23017 := List.mem_singleton.mp v3
  exact w.block (p := 59) (v := 2) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_29_36_2 {k : ℕ} (w : Window 29 36 2 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 28) (m := 29) (L := [0]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%28=0 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 29) (m := 841) (L := [476]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%812=476 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 29) (m := 24389) (L := [4536]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%23548=4536 := List.mem_singleton.mp v3
  rcases (show k%70644=4536 ∨ k%70644=28084 ∨ k%70644=51632 by omega) with h5|h5|h5
  · exact w.block (p := 2437) (v := 1039) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 7) (v := 3) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 13) (v := 8) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_29_17_1 {k : ℕ} (w : Window 29 17 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 28) (m := 29) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_29_17_3 {k : ℕ} (w : Window 29 17 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 28) (m := 29) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_29_25_1 {k : ℕ} (w : Window 29 25 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 28) (m := 29) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_29_25_3 {k : ℕ} (w : Window 29 25 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 28) (m := 29) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_29_33_1 {k : ℕ} (w : Window 29 33 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 28) (m := 29) (L := [1]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%28=1 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 29) (m := 841) (L := [225]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%812=225 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 29) (m := 24389) (L := [21337]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%23548=21337 := List.mem_singleton.mp v3
  exact w.block (p := 59) (v := 55) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_29_33_3 {k : ℕ} (w : Window 29 33 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 28) (m := 29) (L := [24]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%28=24 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 29) (m := 841) (L := [500]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%812=500 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 29) (m := 24389) (L := [20800]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%23548=20800 := List.mem_singleton.mp v3
  exact w.block (p := 5) (v := 2) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_29_41_1 {k : ℕ} (w : Window 29 41 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 28) (m := 29) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_29_41_3 {k : ℕ} (w : Window 29 41 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 28) (m := 29) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

theorem reject_29 {G r d k : ℕ} (w : Window 29 (G^2*r) (G*d) k)
    (hg : 0 < G) (hr : 0 < r) (hd : d=1 ∨ d=3) (hb : 2*(G^2*r)<3*29)
    (hm : 8 ∣ r+3*29) : False := by
  have hmax : G ≤ 6 := by nlinarith only [Nat.le_mul_of_pos_right (G^2) hr,hb]
  have hp : G=1 ∧ r=1 ∨ G=2 ∧ r=1 ∨ G=3 ∧ r=1 ∨ G=4 ∧ r=1 ∨ G=5 ∧ r=1 ∨ G=6 ∧ r=1 ∨ G=1 ∧ r=9 ∨ G=2 ∧ r=9 ∨ G=1 ∧ r=17 ∨ G=1 ∧ r=25 ∨ G=1 ∧ r=33 ∨ G=1 ∧ r=41 := by
    interval_cases G <;> norm_num at hb <;> omega
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hd with rfl|rfl
  · exact no_29_1_1 w
  · exact no_29_1_3 w
  · exact no_29_4_2 w
  · exact no_29_4_6 w
  · exact no_29_9_3 w
  · exact no_29_9_9 w
  · exact no_29_16_4 w
  · exact no_29_16_12 w
  · exact no_29_25_5 w
  · exact no_29_25_15 w
  · exact no_29_36_6 w
  · exact no_29_36_18 w
  · exact no_29_9_1 w
  · exact no_29_9_3 w
  · exact no_29_36_2 w
  · exact no_29_36_6 w
  · exact no_29_17_1 w
  · exact no_29_17_3 w
  · exact no_29_25_1 w
  · exact no_29_25_3 w
  · exact no_29_33_1 w
  · exact no_29_33_3 w
  · exact no_29_41_1 w
  · exact no_29_41_3 w

private theorem no_31_3_1 {k : ℕ} (w : Window 31 3 1 k)
    (e : Extra 31 3 1 k) : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 10) (m := 31) (L := [1, 6]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v1
  have h1 : k%5=1 := by omega
  have v2 := w.filter (s := 62) (m := 961) (L := [6, 161]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v2
  have h2 : k%155=6 := by omega
  have v3 := w.filter (s := 62) (m := 29791) (L := [6, 4811]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v3
  have h3 : k%4805=6 := by omega
  have h4 : k%148955=4811 := e.digit (s := 31) (by decide) h3
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact w.block (p := 297911) (v := 242412) h4 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_31_3_3 {k : ℕ} (w : Window 31 3 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 10) (m := 31) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_31_12_2 {k : ℕ} (w : Window 31 12 2 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 10) (m := 31) (L := [0, 5]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v1
  have h1 : k%5=0 := by omega
  have v2 := w.filter (s := 62) (m := 961) (L := [40, 195]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v2
  have h2 : k%155=40 := by omega
  have v3 := w.filter (s := 62) (m := 29791) (L := [4070, 8875]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v3
  have h3 : k%4805=4070 := by omega
  exact w.block (p := 11471) (v := 3257) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_31_12_6 {k : ℕ} (w : Window 31 12 6 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 10) (m := 31) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_31_27_3 {k : ℕ} (w : Window 31 27 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 10) (m := 31) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_31_27_9 {k : ℕ} (w : Window 31 27 9 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 10) (m := 31) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_31_11_1 {k : ℕ} (w : Window 31 11 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 10) (m := 31) (L := [6]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%10=6 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 31) (m := 961) (L := [256]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%310=256 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 31) (m := 29791) (L := [256]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%9610=256 := List.mem_singleton.mp v3
  rcases (show k%19220=256 ∨ k%19220=9866 by omega) with h5|h5
  · exact w.block (p := 41) (v := 30) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 41) (v := 11) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_31_11_3 {k : ℕ} (w : Window 31 11 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 10) (m := 31) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_31_44_2 {k : ℕ} (w : Window 31 44 2 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 10) (m := 31) (L := [5]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%10=5 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 31) (m := 961) (L := [25]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%310=25 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 31) (m := 29791) (L := [4675]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%9610=4675 := List.mem_singleton.mp v3
  exact w.block (p := 311) (v := 145) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_31_44_6 {k : ℕ} (w : Window 31 44 6 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 10) (m := 31) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_31_19_1 {k : ℕ} (w : Window 31 19 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 10) (m := 31) (L := [6]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%10=6 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 31) (m := 961) (L := [116]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%310=116 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 31) (m := 29791) (L := [3526]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%9610=3526 := List.mem_singleton.mp v3
  rcases (show k%57660=3526 ∨ k%57660=13136 ∨ k%57660=22746 ∨ k%57660=32356 ∨ k%57660=41966 ∨ k%57660=51576 by omega) with h5|h5|h5|h5|h5|h5
  · exact w.block (p := 373) (v := 118) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 61) (v := 37) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 373) (v := 246) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 61) (v := 24) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 61) (v := 8) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 61) (v := 24) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_31_19_3 {k : ℕ} (w : Window 31 19 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 10) (m := 31) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_31_27_1 {k : ℕ} (w : Window 31 27 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 10) (m := 31) (L := [1, 6]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v1
  have h1 : k%5=1 := by omega
  have v2 := w.filter (s := 62) (m := 961) (L := [36, 191]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v2
  have h2 : k%155=36 := by omega
  have v3 := w.filter (s := 62) (m := 29791) (L := [4221, 9026]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v3
  have h3 : k%4805=4221 := by omega
  rcases (show k%9610=4221 ∨ k%9610=9026 by omega) with h5|h5
  · exact w.block (p := 11161) (v := 2219) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact w.block (p := 11) (v := 6) h5 (Sieve.trial_sound (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_31_35_1 {k : ℕ} (w : Window 31 35 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 10) (m := 31) (L := [6]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%10=6 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 31) (m := 961) (L := [276]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%310=276 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 31) (m := 29791) (L := [5546]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%9610=5546 := List.mem_singleton.mp v3
  exact w.block (p := 311) (v := 184) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_31_35_3 {k : ℕ} (w : Window 31 35 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 10) (m := 31) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

private theorem no_31_43_1 {k : ℕ} (w : Window 31 43 1 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 10) (m := 31) (L := [6]) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : k%10=6 := List.mem_singleton.mp v1
  have v2 := w.filter (s := 31) (m := 961) (L := [196]) h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : k%310=196 := List.mem_singleton.mp v2
  have v3 := w.filter (s := 31) (m := 29791) (L := [2366]) h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : k%9610=2366 := List.mem_singleton.mp v3
  exact w.block (p := 311) (v := 57) h3 (Sieve.trial_sound (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem no_31_43_3 {k : ℕ} (w : Window 31 43 3 k)
    : False := by
  have h0 : k%1=0 := Nat.mod_one _
  have v1 := w.filter (s := 10) (m := 31) (L := []) h0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil v1

theorem reject_31 {G r d k : ℕ} (w : Window 31 (G^2*r) (G*d) k)
    (e : Extra 31 (G^2*r) (G*d) k)
    (hg : 0 < G) (hr : 0 < r) (hd : d=1 ∨ d=3) (hb : 2*(G^2*r)<3*31)
    (hm : 8 ∣ r+3*31) : False := by
  have hmax : G ≤ 6 := by nlinarith only [Nat.le_mul_of_pos_right (G^2) hr,hb]
  have hp : G=1 ∧ r=3 ∨ G=2 ∧ r=3 ∨ G=3 ∧ r=3 ∨ G=1 ∧ r=11 ∨ G=2 ∧ r=11 ∨ G=1 ∧ r=19 ∨ G=1 ∧ r=27 ∨ G=1 ∧ r=35 ∨ G=1 ∧ r=43 := by
    interval_cases G <;> norm_num at hb <;> omega
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hd with rfl|rfl
  · exact no_31_3_1 w e
  · exact no_31_3_3 w
  · exact no_31_12_2 w
  · exact no_31_12_6 w
  · exact no_31_27_3 w
  · exact no_31_27_9 w
  · exact no_31_11_1 w
  · exact no_31_11_3 w
  · exact no_31_44_2 w
  · exact no_31_44_6 w
  · exact no_31_19_1 w
  · exact no_31_19_3 w
  · exact no_31_27_1 w
  · exact no_31_27_3 w
  · exact no_31_35_1 w
  · exact no_31_35_3 w
  · exact no_31_43_1 w
  · exact no_31_43_3 w

end Erdos699I3.Label
