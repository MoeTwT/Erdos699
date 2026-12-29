module

public import Erdos699.EightSoloGridJetPoly
public import Erdos699.Eight025ModularQuartic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Integral quartics and auxiliary polynomials at smooth and double points -/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm.SoloGrid.Contact
open Finset Quartic025

set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
set_option exponentiation.threshold 1000000

def coeff (P : Poly) (z : Point) :=
  ∑ i : Fin 15, if (Box.dx i,Box.dy i) = z then P.vector i else 0

private theorem eval_coeff (P : Poly) (X Y : ℤ) :
    evalF (coeff P) X Y = P.val X Y := by
  rw [Poly.val_vector]
  simp only [evalF,coeff,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have hi : (Box.dx i,Box.dy i) ∈ tri 5 := mem_tri.mpr (Nat.lt_succ_of_le (Box.deg i))
  rw [sum_eq_single_of_mem _ hi,ite_eq_left rfl]
  · rfl
  intro z _ hne
  rw [ite_eq_right (Ne.symm hne),zero_mul]

private theorem coeff_bound (P : Poly) (hb : ∀ i, (P.vector i).natAbs ≤ 2^200)
    (z : Point) : (coeff P z).natAbs ≤ 2^204 := by
  refine (Int.natAbs_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum (g:=fun _ => 2^200) ?_) ?_
  · intro i _
    split
    · exact hb i
    simp
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  decide +kernel

private theorem coeff_zero (P : Poly) : coeff P (0,0) = P.val 0 0 := by
  simp [coeff,Fin.sum_univ_succ,Box.dx,Box.dy,Poly.val,Poly.vector]

private theorem coeff_one (P : Poly) :
    coeff P (1,0) = P.d ∧ coeff P (0,1) = P.y := by
  simp [coeff,Fin.sum_univ_succ,Box.dx,Box.dy,Poly.vector]

private theorem coeff_two (P : Poly) :
    coeff P (2,0) = P.c ∧ coeff P (1,1) = P.x ∧ coeff P (0,2) = P.u := by
  simp [coeff,Fin.sum_univ_succ,Box.dx,Box.dy,Poly.vector]

theorem smooth_order (P : Poly) (t s : ℤ)
    (h0 : P.val t s = 0) (hg : (translate P t s).d ≠ 0 ∨ (translate P t s).y ≠ 0) :
    ExactOrder (coeff (translate P t s)) 1 := by
  apply order_one
  · rw [coeff_zero,translate_val,zero_add,zero_add,h0]
  rw [(coeff_one _).1,(coeff_one _).2]
  exact hg

theorem double_order (P : Poly) (t s : ℤ)
    (h0 : P.val t s = 0) (hd : (translate P t s).d = 0) (hy : (translate P t s).y = 0)
    (hg : (translate P t s).c ≠ 0 ∨ (translate P t s).x ≠ 0 ∨ (translate P t s).u ≠ 0) :
    ExactOrder (coeff (translate P t s)) 2 := by
  constructor
  · rintro ⟨x,y⟩ hz
    by_contra! h
    change x+y < 2 at h
    rcases (show x = 0 ∧ y = 0 ∨ x = 1 ∧ y = 0 ∨ x = 0 ∧ y = 1 by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hz (by rw [coeff_zero,translate_val,zero_add,zero_add,h0])
    · exact hz ((coeff_one _).1.trans hd)
    exact hz ((coeff_one _).2.trans hy)
  rcases hg with hg|hg|hg
  · exact ⟨(2,0),rfl,by rw [(coeff_two _).1]; exact hg⟩
  · exact ⟨(1,1),rfl,by rw [(coeff_two _).2.1]; exact hg⟩
  exact ⟨(0,2),rfl,by rw [(coeff_two _).2.2]; exact hg⟩

theorem auxiliary_order {l k r : ℕ} (room : Room l k) (hr : r < 5)
    (hk : l+r ≤ k) (hk' : 5 ≤ k) (P : Poly) (t s : ℤ)
    (hb : ∀ i, ((translate P t s).vector i).natAbs ≤ 2^200)
    (ho : ExactOrder (coeff (translate P t s)) r) :
    ∃ Q : Poly, Q.k = 0 ∧ (∃ X Y : ℤ, Q.val X Y ≠ 0) ∧
      (∀ X Y : ℤ, ∀ L : ℕ, 0 < L → (X-t).natAbs ≤ L → (Y-s).natAbs ≤ L →
        (Q.val X Y).natAbs ≤ 2^19570 * L^4) ∧
      ∀ X Y q : ℤ, q ∣ X-t → q ∣ Y-s → P.val X Y = 0 → q^k ∣ Q.val X Y := by
  let R := translate P t s
  obtain ⟨g,hne,hb',hd⟩ := osculate_order room hr hk hk' ho (fun z _ => coeff_bound R hb z)
  refine ⟨translate (packG g) (-t) (-s),rfl,?_,?_,?_⟩
  · obtain ⟨X,Y,hxy⟩ := packG_ne hne
    exact ⟨X+t,Y+s,by rw [translate_val,add_neg_cancel_right,add_neg_cancel_right]; exact hxy⟩
  · intro X Y L hL hx hy
    rw [translate_val,packG_val,← sub_eq_add_neg,← sub_eq_add_neg]
    exact evalG_bound hb' hL hx hy
  intro X Y q hx hy hp
  rw [translate_val,packG_val,← sub_eq_add_neg,← sub_eq_add_neg]
  apply hd _ _ _ hx hy
  rw [eval_coeff,translate_val,sub_add_cancel,sub_add_cancel,hp]

theorem auxiliary (P : Poly) (t s : ℤ)
    (hb : ∀ i, ((translate P t s).vector i).natAbs ≤ 2^200)
    (h0 : P.val t s = 0) (hg : (translate P t s).d ≠ 0 ∨ (translate P t s).y ≠ 0) :
    ∃ Q : Poly, Q.k = 0 ∧ (∃ X Y : ℤ, Q.val X Y ≠ 0) ∧
      (∀ X Y : ℤ, ∀ L : ℕ, 0 < L → (X-t).natAbs ≤ L → (Y-s).natAbs ≤ L →
        (Q.val X Y).natAbs ≤ 2^19570 * L^4) ∧
      ∀ X Y q : ℤ, q ∣ X-t → q ∣ Y-s → P.val X Y = 0 → q^13 ∣ Q.val X Y :=
  auxiliary_order smooth_room (by decide) (by decide) (by decide) P t s hb (smooth_order P t s h0 hg)

end Erdos699.Peaks.Eight.JointForm.SoloGrid.Contact
