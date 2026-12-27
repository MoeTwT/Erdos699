module

public import Erdos699.EightKrawtchoukDen

/-!
# Cancellation of the fourth power in the eighth moment

The term (N − 7) times the seventh moment still vanishes on every
residue point. Its leading coefficient as a polynomial in N permits
one elimination while keeping the coefficients integral.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Twist

open Krawtchouk
set_option maxHeartbeats 3500000

def H (A B C N : ℤ) : ℤ :=
  (A-2*B)*seq A B C N 8 - C*(N-7)*seq A B C N 7

def E (A B C : ℤ) : ℤ :=
  315*A^3 - 2205*A^2*B + 5040*A*B^2 + 315*A*C - 3836*B^3 - 378*B*C

private abbrev Term := ℤ × ℕ × ℕ × ℕ
private def val (A B C : ℤ) (m : Term) :=
  m.1 * A^m.2.1 * B^m.2.2.1 * C^m.2.2.2

private def terms (A B C : ℤ) (L : List Term) := (L.map (val A B C)).sum

private def norm (L : List Term) := (L.map fun m => m.1.natAbs).sum

private def isWeight (d : ℕ) (m : Term) : Prop :=
  m.2.1 + m.2.2.1 + 2*m.2.2.2 = d

private instance (d : ℕ) (m : Term) : Decidable (isWeight d m) :=
  inferInstanceAs (Decidable (m.2.1 + m.2.2.1 + 2*m.2.2.2 = d))

private theorem terms_bound {A B C : ℤ} {W d : ℕ}
    (ha : A.natAbs ≤ W) (hb : B.natAbs ≤ W) (hc : C.natAbs ≤ W^2)
    (L : List Term) (hw : ∀ m ∈ L, isWeight d m) :
    (terms A B C L).natAbs ≤ norm L * W^d := by
  induction L with
  | nil => simp [terms,norm]
  | cons m l ih =>
    rw [List.forall_mem_cons] at hw
    have hm : (val A B C m).natAbs ≤ m.1.natAbs * W^d := by
      unfold val
      simp only [Int.natAbs_mul,Int.natAbs_pow]
      rw [← show m.2.1 + m.2.2.1 + 2*m.2.2.2 = d from hw.1,
        pow_add, pow_add, pow_mul, ← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _))
        (Nat.pow_le_pow_left hb _)) (Nat.pow_le_pow_left hc _)
    change (val A B C m + terms A B C l).natAbs ≤ (m.1.natAbs + norm l) * W^d
    rw [Nat.add_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add hm (ih hw.2))

private def r0 : List Term :=
  [(1,9,0,0),
   (-30,8,1,0),
   (378,7,2,0),
   (-105,7,0,1),
   (-2604,6,3,0),
   (2037,6,1,1),
   (10689,5,4,0),
   (-15687,5,2,1),
   (1974,5,0,2),
   (-26670,4,5,0),
   (61215,4,3,1),
   (-21000,4,1,2),
   (39332,3,6,0),
   (-127416,3,4,1),
   (79542,3,2,2),
   (-2960,3,0,3),
   (-31176,2,7,0),
   (133956,2,5,1),
   (-128340,2,3,2),
   (10008,2,1,3),
   (10080,1,8,0),
   (-55440,1,6,1),
   (75600,1,4,2),
   (-10080,1,2,3),
   (-5040,1,0,4)]

private def r1 : List Term :=
  [(27,7,0,0),
   (-567,6,1,0),
   (4809,5,2,0),
   (-1323,5,0,1),
   (-21189,4,3,0),
   (16128,4,1,1),
   (51828,3,4,0),
   (-73059,3,2,1),
   (6678,3,0,2),
   (-69180,2,5,0),
   (152358,2,3,1),
   (-36558,2,1,2),
   (45072,1,6,0),
   (-143280,1,4,1),
   (66528,1,2,2),
   (8028,1,0,3),
   (-10080,0,7,0),
   (45360,0,5,1),
   (-40320,0,3,2),
   (-5040,0,1,3)]

private def r2 : List Term :=
  [(189,5,0,0),
   (-2520,4,1,0),
   (12705,3,2,0),
   (-2835,3,0,1),
   (-30198,2,3,0),
   (18081,2,1,1),
   (33684,1,4,0),
   (-37884,1,2,1),
   (-3024,1,0,2),
   (-13896,0,5,0),
   (26604,0,3,1),
   (2916,0,1,2)]

private theorem expand (A B C N : ℤ) :
    H A B C N = (N*C)^3 * E A B C +
      ((N*C)^2*terms A B C r2 + (N*C)*terms A B C r1 + terms A B C r0) := by
  simp only [H, seq, terms, r2, r1, r0, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, val, E]
  push_cast
  ring

private theorem bound {A B C : ℤ} {b W : ℕ}
    (ha : A.natAbs ≤ W) (hb : B.natAbs ≤ b) (hc : C.natAbs ≤ b^2) (hw : b ≤ W) :
    (E A B C - 315*A^3).natAbs ≤ 2^15*b*W^2 := by
  have h1 : (-2205*A^2 + 5040*A*B - 3836*B^2).natAbs ≤ 11081*W^2 := by
    refine (Int.natAbs_sub_le _ _).trans <| (Nat.add_le_add (Int.natAbs_add_le _ _) le_rfl).trans ?_
    simp only [Int.natAbs_mul, Int.natAbs_pow]
    have hb' := hb.trans hw
    refine (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _))
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb'))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb' _))).trans_eq ?_
    norm_num
    ring
  have h2 : (315*A - 378*B).natAbs ≤ 693*W := by
    apply (Int.natAbs_sub_le _ _).trans
    simp only [Int.natAbs_mul]
    refine (Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ (hb.trans hw))).trans_eq ?_
    norm_num
    ring
  rw [show E A B C - 315*A^3 =
    B*(-2205*A^2 + 5040*A*B - 3836*B^2) + C*(315*A-378*B) by unfold E; ring]
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_mul, Int.natAbs_mul]
  have hc' : C.natAbs ≤ b*W := hc.trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ hw)
  refine (Nat.add_le_add (Nat.mul_le_mul hb h1) (Nat.mul_le_mul hc' h2)).trans ?_
  convert Nat.mul_le_mul_right (b*W^2) (by decide : 11774 ≤ 2^15) using 1 <;> ring

theorem cubic_bound {A B C : ℤ} {b W : ℕ}
    (ha : A.natAbs ≤ W) (hb : B.natAbs ≤ b) (hc : C.natAbs ≤ b^2) (hw : b ≤ W) :
    (E A B C).natAbs ≤ 2^16*W^3 ∧
    315*A.natAbs^3 ≤ (E A B C).natAbs + 2^15*b*W^2 := by
  have hd := bound ha hb hc hw
  have hl : (315*A^3).natAbs = 315*A.natAbs^3 := by
    rw [Int.natAbs_mul,Int.natAbs_pow]; rfl
  constructor
  · have hh := Int.natAbs_add_le (E A B C - 315*A^3) (315*A^3)
    rw [sub_add_cancel,hl] at hh
    refine hh.trans ((Nat.add_le_add hd (Nat.mul_le_mul_left 315 (Nat.pow_le_pow_left ha 3))).trans ?_)
    refine (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)) le_rfl).trans ?_
    convert Nat.mul_le_mul_right (W^3) (by decide : 2^15+315 ≤ 2^16) using 1
    ring
  · have hh := Int.natAbs_sub_le (E A B C) (E A B C - 315*A^3)
    rw [sub_sub_cancel,hl] at hh
    exact hh.trans (Nat.add_le_add_left hd _)

theorem tail {A B C : ℤ} {W n : ℕ}
    (ha : A.natAbs ≤ W) (hb : B.natAbs ≤ W) (hc : C.natAbs ≤ W^2)
    (hw : W^2 ≤ n*C.natAbs) :
    (H A B C n - ((n:ℤ)*C)^3*E A B C).natAbs ≤ 2^25*(n*C.natAbs)^2*W^5 := by
  let U := n*C.natAbs
  have h0 : (terms A B C r0).natAbs ≤ 2^23*W^9 :=
    (terms_bound ha hb hc r0 (by decide +kernel : ∀ m ∈ r0, isWeight 9 m)).trans
      (Nat.mul_le_mul_right _ (by decide +kernel))
  have h1 : (terms A B C r1).natAbs ≤ 2^23*W^7 :=
    (terms_bound ha hb hc r1 (by decide +kernel : ∀ m ∈ r1, isWeight 7 m)).trans
      (Nat.mul_le_mul_right _ (by decide +kernel))
  have h2 : (terms A B C r2).natAbs ≤ 2^23*W^5 :=
    (terms_bound ha hb hc r2 (by decide +kernel : ∀ m ∈ r2, isWeight 5 m)).trans
      (Nat.mul_le_mul_right _ (by decide +kernel))

  rw [expand,add_sub_cancel_left]
  refine (Int.natAbs_add_le _ _).trans <| (Nat.add_le_add (Int.natAbs_add_le _ _) le_rfl).trans ?_
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have h1' : U*(2^23*W^7) ≤ 2^23*U^2*W^5 := by
    convert Nat.mul_le_mul_left (2^23*U*W^5) hw using 1 <;> unfold U <;> ring
  have h0' : 2^23*W^9 ≤ 2^23*U^2*W^5 := by
    convert Nat.mul_le_mul_left (2^23*W^5) (Nat.pow_le_pow_left hw 2) using 1
    all_goals try unfold U
    all_goals ring
  refine (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h2)
    ((Nat.mul_le_mul_left U h1).trans h1')) (h0.trans h0')).trans ?_
  convert Nat.mul_le_mul_right (U^2*W^5) (by decide : 2^23+2^23+2^23 ≤ 2^25) using 1 <;>
    unfold U <;> ring

end Erdos699.Peaks.Eight.Twist
