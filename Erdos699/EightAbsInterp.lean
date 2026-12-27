module

public import Erdos699.EightAbsBase

/-!
# An auxiliary polynomial for four arbitrary small positions

Put d = ⌊28r/83⌋. There are 3r + 3d + 3 coefficients and 4r Taylor
coefficients to match. Since the degree in the second variable is two, the
interpolation equations only require evaluations in that variable.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Abs
open Finset Polynomial

set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1000000000

private abbrev Vec (d H : ℕ) := Fin (d+1) → Fin (2^H)

private def poly {d H : ℕ} (v : Vec d H) : ℤ[X] :=
  ofFn (d+1) fun i => ((v i).val:ℤ)

private theorem poly_degree {d H : ℕ} (v : Vec d H) : (poly v).natDegree ≤ d :=
  Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)

private theorem poly_coeff {d H : ℕ} (v : Vec d H) (i : ℕ) :
    0 ≤ (poly v).coeff i ∧ (poly v).coeff i ≤ (2^H:ℕ) := by
  unfold poly
  by_cases hi : i < d+1
  · rw [ofFn_coeff_eq_val_of_lt _ hi]
    have := (v ⟨i,hi⟩).isLt
    omega
  rw [ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi)]
  exact ⟨le_rfl, Int.natCast_nonneg _⟩

private theorem poly_inj {d H : ℕ} {v w : Vec d H} (h : poly v - poly w = 0) : v = w := by
  have hh := injective_ofFn (R:=ℤ) (d+1) (sub_eq_zero.mp h)
  funext i
  exact Fin.ext (Int.ofNat_inj.mp (congrFun hh i))

private theorem diff_bound {d H : ℕ} (v w : Vec d H) :
    (poly v - poly w).natDegree ≤ d ∧ ∀ i, ((poly v - poly w).coeff i).natAbs ≤ 2^H := by
  refine ⟨(natDegree_sub_le _ _).trans (max_le (poly_degree _) (poly_degree _)), fun i => ?_⟩
  rw [coeff_sub]
  have := poly_coeff v i
  have := poly_coeff w i
  omega

private theorem small_jet {r d s : ℕ} (hr : 397 ≤ r) (hs : s < 8) (hd : d ≤ (2*r+28*r/83-(2+min 1 (r/510))))
    (v : Vec d (4000*r)) (i : ℕ) :
    (jet (poly v) s i).natAbs ≤ 2^((4012*r-9)) := by
  have h (j : ℕ) : ((poly v).coeff j).natAbs ≤ 2^(4000*r) := by
    have := poly_coeff v j
    omega
  refine (jet_bound i (poly_degree v) h (le_of_lt hs) (by decide)).trans ?_
  rw [show 8 = 2^3 by decide, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private abbrev Values (r : ℕ) :=
  Vec ((2*r+28*r/83-(2+min 1 (r/510)))) (4000*r) × Vec ((r+28*r/83)) (4000*r) × Vec ((28*r/83+(2+min 1 (r/510)))) (4000*r)

private def test {r : ℕ} (v : Values r) (s i : ℕ) : ℤ :=
  jet (form (poly v.1) (poly v.2.1) (poly v.2.2) s) s i

private theorem test_bound {r s : ℕ} (hr : 397 ≤ r) (v : Values r) (hs : s < 8)
    (i : ℕ) : (test v s i).natAbs ≤ 2^((4012*r-2)) := by
  rw [test, jet_form]
  refine (Int.natAbs_add_le _ _).trans (le_trans
    (Nat.add_le_add (Int.natAbs_add_le _ _) le_rfl) ?_)
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  refine (Nat.add_le_add (Nat.add_le_add (small_jet hr hs le_rfl v.1 i)
    (Nat.mul_le_mul hs.le (small_jet hr hs (by omega) v.2.1 i)))
    (Nat.mul_le_mul (Nat.pow_le_pow_left hs.le 2) (small_jet hr hs (by omega) v.2.2 i))).trans ?_
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 7+(4012*r-9) ≤ (4012*r-2)))
  rw [pow_add]
  omega

private def encode {r : ℕ} (hr : 397 ≤ r) (v : Values r) {s : ℕ} (hs : s < 8) (i : ℕ) :
    Fin (2^(4012*r)) :=
  ⟨(test v s i + (2^((4012*r-2)):ℕ)).toNat, by
    have ht := test_bound hr v hs i
    have hu : 2^2 * 2^((4012*r-2)) ≤ (2:ℕ)^(4012*r) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hp : 0 < (2:ℕ)^((4012*r-2)) := Nat.pow_pos (by decide)
    omega⟩

private theorem encode_eq {r s i : ℕ} (hr : 397 ≤ r) {v w : Values r} (hs : s < 8)
    (h : encode hr v hs i = encode hr w hs i) : test v s i = test w s i := by
  have hh := congrArg Fin.val h
  change (test v s i + (2^((4012*r-2)):ℕ)).toNat = (test w s i + (2^((4012*r-2)):ℕ)).toNat at hh
  have := test_bound hr v hs i
  have := test_bound hr w hs i
  omega

private theorem count {r : ℕ} (hr : 397 ≤ r) :
    Fintype.card (Fin 4 → Fin r → Fin (2^(4012*r))) < Fintype.card (Values r) := by
  simp only [Values, Vec, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← pow_mul,
    ← pow_add]
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  have h : 4012 * r * 4 < 4000 * ((2*r+28*r/83-(2+min 1 (r/510))+1) +
      (r+28*r/83+1) + (28*r/83+(2+min 1 (r/510))+1)) := by omega
  convert Nat.mul_lt_mul_of_pos_right h (by omega : 0 < r) using 1 <;> ring

theorem interpolate {r : ℕ} (hr : 397 ≤ r) (s : Fin 4 → ℕ) (hs : ∀ a, s a < 8) :
    ∃ A B D : ℤ[X], A.natDegree ≤ (2*r+28*r/83-(2+min 1 (r/510))) ∧ B.natDegree ≤ (r+28*r/83) ∧ D.natDegree ≤ (28*r/83+(2+min 1 (r/510))) ∧
      (∀ i, (A.coeff i).natAbs ≤ 2^(4000*r)) ∧
      (∀ i, (B.coeff i).natAbs ≤ 2^(4000*r)) ∧
      (∀ i, (D.coeff i).natAbs ≤ 2^(4000*r)) ∧
      (A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) ∧ ∀ a, ∀ i < r, jet (form A B D (s a)) (s a) i = 0 := by
  let f : Values r → Fin 4 → Fin r → Fin (2^(4012*r)) :=
    fun v a i => encode hr v (hs a) i.val
  obtain ⟨v,w,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (count hr)
  have ha := diff_bound v.1 w.1
  have hb := diff_bound v.2.1 w.2.1
  have hd := diff_bound v.2.2 w.2.2
  refine ⟨_,_,_,ha.1,hb.1,hd.1,ha.2,hb.2,hd.2,?_,?_⟩
  · by_contra! h
    exact hne (Prod.ext (poly_inj h.1) (Prod.ext (poly_inj h.2.1) (poly_inj h.2.2)))
  · intro a i hi
    have h := encode_eq hr (v:=v) (w:=w) (i:=i) (hs a)
      (congrFun (congrFun he a) ⟨i,hi⟩)
    simp only [test, jet_form] at h
    rw [jet_form, jet_sub, jet_sub, jet_sub]
    rw [← sub_eq_zero] at h
    convert h using 1
    ring

end Erdos699.Peaks.Eight.Abs
