module

public import Erdos699.TenMode

/-!
# Checking factorial ratios for asymmetric Padé forms

At a prime power q, a balanced quotient of factorials gives a periodic
sum of floors in r/q. It suffices to test the jumps of its positive
terms. A value of one is allowed only when the three degree residues
add to at least 2q, which forces a carry in every coefficient.
-/

@[expose] public section
namespace Erdos699.Pade.FloorRatio
open Finset

def floors (A : List ℕ) (r q : ℕ) := (A.map fun a => a*r/q).sum

def fact (A : List ℕ) (r : ℕ) := (A.map fun a => (a*r).factorial).prod

theorem fact_pos (A : List ℕ) (r : ℕ) : 0 < fact A r := by
  induction A with
  | nil => simp [fact]
  | cons a A ih => exact Nat.mul_pos (Nat.factorial_pos _) ih

private theorem floors_le {A : List ℕ} {r q v w : ℕ}
    (h : ∀ a ∈ A, a*r/q ≤ a*v/w) : floors A r q ≤ floors A v w := by
  induction A with
  | nil => exact le_rfl
  | cons a A ih =>
    exact Nat.add_le_add (h a (by simp)) (ih (fun k hk => h k (by simp [hk])))

private theorem scaled {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : a*d ≤ c*b) (k : ℕ) : k*a/b ≤ k*c/d := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  apply Nat.le_of_mul_le_mul_right _ hb
  calc
    _ = ((k*a/b)*b)*d := by ac_rfl
    _ ≤ k*a*d := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ ≤ k*c*b := by rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left _ h

private theorem periodic (A : List ℕ) (r q : ℕ) (hq : 0 < q) :
    floors A r q = floors A (r%q) q + A.sum * (r/q) := by
  induction A with
  | nil => simp [floors]
  | cons a A ih =>
    have he : a*r/q = a*(r%q)/q + a*(r/q) := by
      conv_lhs => rw [← Nat.mod_add_div r q]
      rw [Nat.mul_add, Nat.mul_left_comm a q, Nat.add_mul_div_left _ _ hq]
    change a*r/q + floors A r q = a*(r%q)/q + floors A (r%q) q + (a+A.sum)*(r/q)
    rw [ih, he, add_mul]
    omega

def good (A B : List ℕ) : Bool :=
  decide (A.sum = B.sum ∧ A ≠ []) &&
  A.all fun k => decide (0 < k) &&
    (List.range k).all fun i => decide (floors A i k ≤ floors B i k)

theorem good_sound {A B : List ℕ} (h : good A B = true) {q : ℕ} (hq : 0 < q) (r : ℕ) :
    floors A r q ≤ floors B r q := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  rw [periodic _ r q hq, periodic B r q hq, h.1.1]
  apply Nat.add_le_add_right
  let u := r%q
  have hu : u < q := Nat.mod_lt _ hq
  have hs : A.toFinset.Nonempty := by
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil A h.1.2
    exact ⟨a, List.mem_toFinset.mpr ha⟩
  obtain ⟨k,hk,hm⟩ := exists_max_image A.toFinset
    (fun a => ((a*u/q : ℕ) : ℚ) / a) hs
  have hk' := h.2 k (List.mem_toFinset.mp hk)
  have hp := hk'.1
  have hi : k*u/q < k := (Nat.div_lt_iff_lt_mul hq).mpr (Nat.mul_lt_mul_of_pos_left hu hp)
  refine le_trans ?_ ((hk'.2 _ hi).trans ?_)
  · apply floors_le
    intro a ha
    have ha' := (h.2 a ha).1
    have hh := (div_le_div_iff₀ (by exact_mod_cast ha' : (0 : ℚ) < a)
      (by exact_mod_cast hp : (0 : ℚ) < k)).mp (hm a (List.mem_toFinset.mpr ha))
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [Nat.mul_comm a (k*u/q)]
    exact_mod_cast hh
  · exact floors_le fun a _ => scaled hp hq
      (by rw [Nat.mul_comm u]; exact Nat.div_mul_le_self _ _) a

def test (x y z : ℕ) (A B : List ℕ) : Bool :=
  good (x :: y :: z :: (A ++ A)) ((x+y+z) :: (B ++ B))

private theorem bound {x y z r q : ℕ} {A B : List ℕ} (ht : test x y z A B = true)
    (hq : 0 < q) :
    2*floors A r q + x*r/q + y*r/q + z*r/q ≤
      2*floors B r q + (x+y+z)*r/q := by
  have h := good_sound ht hq r
  simp only [floors, List.map_cons, List.map_append, List.sum_cons, List.sum_append] at h ⊢
  omega

private theorem residues {x y z r q : ℕ} {A B : List ℕ} (ht : test x y z A B = true)
    (hq : 0 < q) (h : floors B r q < floors A r q) :
    floors A r q ≤ floors B r q + 1 ∧ 2*q ≤ x*r%q + y*r%q + z*r%q := by
  have hi := Nat.mul_le_mul_right q (bound (r:=r) ht hq)
  have hx := Nat.mod_add_div (x*r) q
  have hy := Nat.mod_add_div (y*r) q
  have hz := Nat.mod_add_div (z*r) q
  have ht' := Nat.div_mul_le_self ((x+y+z)*r) q
  have hm := Nat.mul_le_mul_right q h
  have hx' := Nat.mod_lt (x*r) hq
  have hy' := Nat.mod_lt (y*r) hq
  have hz' := Nat.mod_lt (z*r) hq
  rw [mul_comm q] at hx hy hz
  simp only [add_mul, mul_assoc 2] at hi
  simp only [add_mul] at ht'
  rw [Nat.succ_mul] at hm
  constructor
  · by_contra! hn
    have hh := Nat.mul_le_mul_right q hn
    rw [Nat.succ_mul, Nat.succ_mul] at hh
    omega
  · omega


private theorem carry {x y z r q i j s m : ℕ} {A B : List ℕ}
    (ht : test x y z A B = true) (hq : 1 < q) (hs : s ≤ 1)
    (hk : (i+j = y*r+s ∧ m = z*r) ∨ (i+j = z*r ∧ m = y*r+s)) :
    floors A r q ≤ floors B r q + (if q ≤ 1%q + (y*r)%q then 1 else 0) +
      ((if q ≤ i%q + (x*r)%q then 1 else 0) + (if q ≤ j%q + m%q then 1 else 0)) := by
  by_cases h : floors A r q ≤ floors B r q
  · omega
  obtain ⟨h1,h2⟩ := residues ht (by omega : 0 < q) (lt_of_not_ge h)
  rw [Nat.mod_eq_of_lt hq]
  by_cases hk' : q ≤ 1 + (y*r)%q
  · rw [ite_eq_left hk']; omega
  have hr : (y*r)%q ≤ (y*r+s)%q := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : s < q),
      Nat.mod_eq_of_lt (by omega : (y*r)%q+s < q)]
    omega
  have hr' : (i+j)%q ≤ i%q + j%q := by
    rw [Nat.add_mod]
    exact Nat.mod_le _ _
  have hsum : 2*q ≤ x*r%q + (i%q+j%q) + m%q := by
    rcases hk with ⟨he,rfl⟩|⟨he,rfl⟩ <;> rw [he] at hr' <;> omega
  split_ifs <;> omega

private theorem eval_fact {p b r : ℕ} (hp : p.Prime) (A : List ℕ)
    (hb : Nat.log p (A.sum*r) < b) :
    (fact A r).factorization p = ∑ d ∈ Ico 1 b, floors A r (p^d) := by
  induction A with
  | nil => simp [fact, floors]
  | cons a A ih =>
    rw [List.sum_cons,add_mul] at hb
    have h1 : Nat.log p (a*r) < b := (Nat.log_mono_right (Nat.le_add_right _ _)).trans_lt hb
    have h2 : Nat.log p (A.sum*r) < b := (Nat.log_mono_right (Nat.le_add_left _ _)).trans_lt hb
    change ((a*r).factorial * fact A r).factorization p =
      ∑ d ∈ Ico 1 b, (a*r/(p^d) + floors A r (p^d))
    rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (fact_pos _ _).ne',
      Finsupp.add_apply, Nat.factorization_factorial hp h1, ih h2, sum_add_distrib]

theorem coefficient_dvd {x y z r i j s m : ℕ} {A B : List ℕ}
    (ht : test x y z A B = true) (hs : s ≤ 1)
    (hk : (i+j = y*r+s ∧ m = z*r) ∨ (i+j = z*r ∧ m = y*r+s)) :
    fact A r ∣ (fact B r * (y*r+1)) *
      ((x*r+1).multichoose i * (m+1).multichoose j) := by
  rw [Nat.multichoose_eq, Nat.multichoose_eq, show x*r+1+i-1 = i+x*r by omega,
    show m+1+j-1 = j+m by omega, ← Nat.choose_one_right (y*r+1)]
  have hd := (fact_pos A r).ne'
  have ha := (fact_pos B r).ne'
  have hb := (Nat.choose_pos (by omega : 1 ≤ y*r+1)).ne'
  have hi := (Nat.choose_pos (by omega : i ≤ i+x*r)).ne'
  have hj := (Nat.choose_pos (by omega : j ≤ j+m)).ne'
  apply (Nat.factorization_prime_le_iff_dvd hd
    (mul_ne_zero (mul_ne_zero ha hb) (mul_ne_zero hi hj))).mp
  intro p hp
  let b := Nat.log p (A.sum*r+B.sum*r+y*r+i+x*r+j+m+10) + 1
  have hlog {k : ℕ} (h : k ≤ A.sum*r+B.sum*r+y*r+i+x*r+j+m+10) : Nat.log p k < b :=
    Nat.lt_succ_of_le (Nat.log_mono_right h)
  rw [Nat.factorization_mul (mul_ne_zero ha hb) (mul_ne_zero hi hj),
    Nat.factorization_mul ha hb, Nat.factorization_mul hi hj]
  simp only [Finsupp.coe_add, Pi.add_apply]
  rw [eval_fact hp A (hlog (by omega)), eval_fact hp B (hlog (by omega)),
    Nat.factorization_choose hp (by omega : 1 ≤ y*r+1) (hlog (by omega)),
    Nat.factorization_choose hp (by omega : i ≤ i+x*r) (hlog (by omega)),
    Nat.factorization_choose hp (by omega : j ≤ j+m) (hlog (by omega))]
  simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, card_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro d hd'
  exact carry ht (one_lt_pow₀ hp.one_lt (by have := (mem_Ico.mp hd').1; omega)) hs hk

theorem form_dvd {x y z r k s m : ℕ} {A B : List ℕ}
    (ht : test x y z A B = true) (hs : s ≤ 1)
    (hk : (k = y*r+s ∧ m = z*r) ∨ (k = z*r ∧ m = y*r+s)) (X Y : ℤ) :
    (fact A r : ℤ) ∣ ((fact B r * (y*r+1) : ℕ) : ℤ) * R (k+1) (x*r+1) (m+1) X Y := by
  rw [R, Finset.mul_sum]
  apply dvd_sum
  intro w hw
  rw [← mul_assoc, ← mul_assoc]
  apply dvd_mul_of_dvd_left
  apply dvd_mul_of_dvd_left
  exact_mod_cast coefficient_dvd (i:=w.1) (j:=w.2) ht hs (by rw [mem_antidiagonal.mp hw]; exact hk)

end Erdos699.Pade.FloorRatio
