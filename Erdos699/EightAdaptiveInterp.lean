module

public import Erdos699.EightMixedGap
import all Erdos699.EightAbsInterp

/-!
# Interpolation with unequal orders at the four primes

The dimension argument uses the total number of conditions. It
therefore permits moving conditions between the four residue pairs.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Adaptive
open Abs Polynomial

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

def primeFor (a : Fin 4) := [2,3,5,7].getD a.val 2

private theorem short_jet {r d s : ℕ} (hr : 303 ≤ r) (hs : s < 8) (hd : d ≤ (2*r+28*r/83-(2+min 1 (r/510))))
    (v : Vec d (4000*r)) (i : ℕ) :
    (jet (poly v) s i).natAbs ≤ 2^((4012*r-9)) := by
  have h (j : ℕ) : ((poly v).coeff j).natAbs ≤ 2^(4000*r) := by
    have := poly_coeff v j
    omega
  refine (jet_bound i (poly_degree v) h (le_of_lt hs) (by decide)).trans ?_
  rw [show 8 = 2^3 by decide, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem box_count {r : ℕ} (hr : 303 ≤ r) :
    Fintype.card (Fin 4 → Fin r → Fin (2^(4012*r))) < Fintype.card (Values r) := by
  simp only [Values, Vec, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← pow_mul,
    ← pow_add]
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  have h : 4012 * r * 4 < 4000 * ((2*r+28*r/83-(2+min 1 (r/510))+1) +
      (r+28*r/83+1) + (28*r/83+(2+min 1 (r/510))+1)) := by omega
  convert Nat.mul_lt_mul_of_pos_right h (by omega : 0 < r) using 1 <;> ring

private def pairedTest {r : ℕ} (v : Values r) (s t i : ℕ) : ℤ :=
  jet (form (poly v.1) (poly v.2.1) (poly v.2.2) t) s i

private theorem pairedTest_bound {r s t : ℕ} (hr : 303 ≤ r) (v : Values r) (hs : s < 8) (ht : t < 8)
    (i : ℕ) : (pairedTest v s t i).natAbs ≤ 2^((4012*r-2)) := by
  rw [pairedTest, jet_form]
  refine (Int.natAbs_add_le _ _).trans (le_trans
    (Nat.add_le_add (Int.natAbs_add_le _ _) le_rfl) ?_)
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  refine (Nat.add_le_add (Nat.add_le_add (short_jet hr hs le_rfl v.1 i)
    (Nat.mul_le_mul ht.le (short_jet hr hs (by omega) v.2.1 i)))
    (Nat.mul_le_mul (Nat.pow_le_pow_left ht.le 2) (short_jet hr hs (by omega) v.2.2 i))).trans ?_
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 7+(4012*r-9) ≤ (4012*r-2)))
  rw [pow_add]
  omega

private def packPair {r : ℕ} (hr : 303 ≤ r) (v : Values r) {s t : ℕ} (hs : s < 8) (ht : t < 8) (i : ℕ) :
    Fin (2^(4012*r)) :=
  ⟨(pairedTest v s t i + (2^((4012*r-2)):ℕ)).toNat, by
    have ht := pairedTest_bound hr v hs ht i
    have hu : 2^2 * 2^((4012*r-2)) ≤ (2:ℕ)^(4012*r) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hp : 0 < (2:ℕ)^((4012*r-2)) := Nat.pow_pos (by decide)
    omega⟩

private theorem packPair_eq {r s t i : ℕ} (hr : 303 ≤ r) {v w : Values r} (hs : s < 8) (ht : t < 8)
    (h : packPair hr v hs ht i = packPair hr w hs ht i) : pairedTest v s t i = pairedTest w s t i := by
  have hh := congrArg Fin.val h
  change (pairedTest v s t i + (2^((4012*r-2)):ℕ)).toNat = (pairedTest w s t i + (2^((4012*r-2)):ℕ)).toNat at hh
  have := pairedTest_bound hr v hs ht i
  have := pairedTest_bound hr w hs ht i
  omega

private theorem capacity {r : ℕ} (hr : 303 ≤ r) (K : ℕ → ℕ)
    (hk : K 2 + K 3 + K 5 + K 7 ≤ 4*r) :
    Fintype.card ((a : Fin 4) → Fin (K (primeFor a)) → Fin (2^(4012*r))) <
      Fintype.card (Values r) := by
  apply lt_of_le_of_lt _ (box_count hr)
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_fin, Fin.prod_univ_succ]
  change (2^(4012*r))^(K 2) * ((2^(4012*r))^(K 3) * ((2^(4012*r))^(K 5) *
    ((2^(4012*r))^(K 7) * 1))) ≤ ((2^(4012*r))^r)^4
  rw [mul_one, ← pow_add, ← pow_add, ← pow_add, ← pow_mul (2^(4012*r)) r 4]
  exact Nat.pow_le_pow_right (n := 2^(4012*r)) (by positivity) (by omega)

theorem interpolate {r : ℕ} (hr : 303 ≤ r) (K : ℕ → ℕ)
    (hk : K 2 + K 3 + K 5 + K 7 ≤ 4*r) (s t : Fin 4 → ℕ)
    (hs : ∀ a, s a < 8) (ht : ∀ a, t a < 8) :
    ∃ A B D : ℤ[X], A.natDegree ≤ (2*r+28*r/83-(2+min 1 (r/510))) ∧ B.natDegree ≤ (r+28*r/83) ∧ D.natDegree ≤ (28*r/83+(2+min 1 (r/510))) ∧
      (∀ i, (A.coeff i).natAbs ≤ 2^(4000*r)) ∧
      (∀ i, (B.coeff i).natAbs ≤ 2^(4000*r)) ∧
      (∀ i, (D.coeff i).natAbs ≤ 2^(4000*r)) ∧
      (A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) ∧ ∀ a, ∀ i < K (primeFor a), jet (form A B D (t a)) (s a) i = 0 := by
  let f : Values r → (a : Fin 4) → Fin (K (primeFor a)) → Fin (2^(4012*r)) :=
    fun v a i => packPair hr v (hs a) (ht a) i.val
  obtain ⟨v,w,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (capacity hr K hk)
  have ha := diff_bound v.1 w.1
  have hb := diff_bound v.2.1 w.2.1
  have hd := diff_bound v.2.2 w.2.2
  refine ⟨_,_,_,ha.1,hb.1,hd.1,ha.2,hb.2,hd.2,?_,?_⟩
  · by_contra! h
    exact hne (Prod.ext (poly_inj h.1) (Prod.ext (poly_inj h.2.1) (poly_inj h.2.2)))
  · intro a i hi
    have h := packPair_eq hr (v:=v) (w:=w) (i:=i) (hs a) (ht a)
      (congrFun (congrFun he a) ⟨i,hi⟩)
    simp only [pairedTest, jet_form] at h
    rw [jet_form, jet_sub, jet_sub, jet_sub]
    rw [← sub_eq_zero] at h
    convert h using 1
    ring

end Erdos699.Peaks.Eight.Adaptive
