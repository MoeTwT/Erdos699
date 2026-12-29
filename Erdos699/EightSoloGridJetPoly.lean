module

public import Erdos699.EightSoloGridJet
public import Erdos699.Eight025Monomial
public import Erdos699.Eight025SmallQuarticTools
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Converting a translated contact polynomial to the integral quartic interface -/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm.SoloGrid.Contact
open Finset Quartic025

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def translate (P : Poly) (t s : ℤ) : Poly :=
  let q := P.q+t*P.p
  let u := P.u+t*P.s+t^2*P.r
  let y := P.y+t*P.x+t^2*P.w+t^3*P.v
  let l := P.s+2*t*P.r
  let w := P.w+3*t*P.v
  let x := P.x+2*t*P.w+3*t^2*P.v
  let b := P.b+4*t*P.a
  let c := P.c+3*t*P.b+6*t^2*P.a
  let d := P.d+2*t*P.c+3*t^2*P.b+4*t^3*P.a
  let e := P.e+t*P.d+t^2*P.c+t^3*P.b+t^4*P.a
  ⟨P.k, P.p, q+4*s*P.k, P.r, l+3*s*P.p, u+3*s*q+6*s^2*P.k,
   P.v, w+2*s*P.r, x+2*s*l+3*s^2*P.p, y+2*s*u+3*s^2*q+4*s^3*P.k,
   P.a, b+s*P.v, c+s*w+s^2*P.r, d+s*x+s^2*l+s^3*P.p, e+s*y+s^2*u+s^3*q+s^4*P.k⟩

theorem translate_val (P : Poly) (t s X Y : ℤ) :
    (translate P t s).val X Y = P.val (X+t) (Y+s) := by
  unfold translate Poly.val
  dsimp only
  ring

def index (i : Fin 14) : A :=
  ⟨(Box.dx i.succ, Box.dy i.succ), (by
    have ht : ∀ j : Fin 14,
        (Box.dx j.succ,Box.dy j.succ) ∈ (tri 5).erase (0,4) := by decide +kernel
    exact ht i)⟩

private theorem index_bij : Function.Bijective index := by
  have hi : ∀ i j : Fin 14, index i = index j → i = j := by decide +kernel
  exact (Fintype.bijective_iff_injective_and_card index).mpr
    ⟨fun _ _ => hi _ _,by rw [Fintype.card_fin,Fintype.card_coe]; decide +kernel⟩

def vector (g : A → ℤ) : Fin 15 → ℤ :=
  Fin.cases 0 (fun i => g (index i))

def packG (g : A → ℤ) : Poly := Box.pack (vector g)

theorem packG_val (g : A → ℤ) (X Y : ℤ) :
    (packG g).val X Y = evalG g X Y := by
  unfold packG evalG
  rw [Box.val_pack, Fin.sum_univ_succ]
  have he := Equiv.sum_comp (Equiv.ofBijective index index_bij)
    (fun u => g u * term X Y u.val)
  simp only [vector,Fin.cases_zero,zero_mul,zero_add,Fin.cases_succ]
  exact he

theorem packG_ne {g : A → ℤ} (hne : ∃ u, g u ≠ 0) :
    ∃ X Y : ℤ, (packG g).val X Y ≠ 0 := by
  obtain ⟨u,hu⟩ := hne
  obtain ⟨i,rfl⟩ := index_bij.surjective u
  exact Poly.exists_ne_zero (Box.pack_ne (a:=vector g) ⟨i.succ,by simpa [vector] using hu⟩)

theorem evalG_bound {g : A → ℤ} {D L : ℕ} (hb : ∀ i, (g i).natAbs ≤ 2^D)
    {X Y : ℤ} (hL : 0 < L) (hx : X.natAbs ≤ L) (hy : Y.natAbs ≤ L) :
    (evalG g X Y).natAbs ≤ 2^(D+4) * L^4 := by
  refine (Int.natAbs_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum (g:=fun _ => 2^D*L^4) ?_) ?_
  · intro z _
    have hz := mem_tri.mp (mem_of_mem_erase z.property)
    rw [Int.natAbs_mul,term,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow]
    apply Nat.mul_le_mul (hb z)
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left hx _) (Nat.pow_le_pow_left hy _)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right hL (by omega)
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id,
    ← mul_assoc,mul_comm _ (2^D),pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide +kernel))

end Erdos699.Peaks.Eight.JointForm.SoloGrid.Contact
