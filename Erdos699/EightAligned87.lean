module

public import Erdos699.EightInterpolation
import all Erdos699.NineJet
import all Erdos699.FourteenJet
import all Erdos699.SevenJetPack
import all Erdos699.SevenTaylor
import all Erdos699.SevenJetModel
import all Erdos699.SevenJetDenseWide

public import Erdos699.EightAligned
public import Erdos699.EightEarlyFlatThreePoly87
import all Erdos699.EightSigned
import all Erdos699.EightEarlyFlatThreePoly87

/-!
# Tracking both axis products in the degree-87 certificate

The eliminated small factors may be restored inside the divisibility
statement while staying out of the upper bound.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Aligned

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1000000000

def pairedPart (n x : ℕ) (a : ℕ → ℕ) := axisPart n x a * axisPart n (n-x) a

namespace Signed
open Erdos699.Seven Erdos699.Seven.Jet Erdos699.Seven.Jet.Pack Finset
open Fourteen.Interpolation Nine.Interpolation

private theorem aligned_witness {L R : Table} {n j D B A : ℕ} {m axis : ℕ → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (ha : ∑ s ∈ range 8, axis s = A)
    (hg : Good L R D B m axis)
    (hne : horner L (j-8) (n-j-j) ≠ horner R (j-8) (n-j-j)) :
    ∃ F : ℕ, 0 < F ∧ F ≤ (pairedPart n j axis * 2^B) * n^D ∧
      Covers j (n-j) (F * 210^(n*(A+A))) m := by
  obtain ⟨dl,dr,hwt,hv⟩ := hg
  let G := ((horner L (j-8) (n-j-j) : ℤ) - horner R (j-8) (n-j-j)).natAbs
  have hG : 0 < G := by
    unfold G
    omega
  have hu (T : Table) (ht : degree (terms T) D) :
      horner T (j-8) (n-j-j) ≤ weight (terms T) * n^D := by
    rw [horner_eval, Nat.sub_add_cancel (by omega : 8 ≤ j)]
    exact upper ht (by omega) (by omega) (by omega)
  have hgn : G ≤ 2^B * n^D := by
    apply le_trans _ (Nat.mul_le_mul_right _ hwt)
    rw [add_mul]
    exact (Int.natAbs_sub_le _ _).trans (by
      rw [Int.natAbs_natCast,Int.natAbs_natCast]
      exact Nat.add_le_add (hu L dl) (hu R dr))
  let F := pairedPart n j axis * G
  have hF : 0 < F :=
    Nat.mul_pos (Nat.mul_pos (axis_pos (by omega) _) (axis_pos (by omega) _)) hG
  have hbound : F ≤ (pairedPart n j axis * 2^B) * n^D :=
    (Nat.mul_le_mul_left _ hgn).trans_eq (Nat.mul_assoc _ _ _).symm
  refine ⟨F, hF, hbound, ?_⟩
  intro s t q hst hs ht
  have hn := hs.add ht
  rw [Nat.add_sub_of_le (by omega : j ≤ n)] at hn
  have hs' := axis_dvd ha hst hs hn
  have ht' : q^axis t ∣ axisPart n (n-j) axis * (210^n)^A :=
    axis_dvd ha (by omega : t+s < 8) ht (by rw [Nat.add_comm t s]; exact hn)
  have hd := divides_diff dl dr (by omega : 8 ≤ j) (by omega : j ≤ n-j) hs ht (hv s t hst)
  apply (pow_dvd_pow q (by omega : m (s+t) ≤ axis s + axis t +
    (m (s+t) - (axis s + axis t)))).trans
  rw [pow_add,pow_add, pow_mul 210 n (A+A), pow_add]
  unfold F pairedPart
  rw [show ∀ a b c d : ℕ, a*b*c*(d*d) = a*d*(b*d)*c by intros; ring]
  exact mul_dvd_mul (mul_dvd_mul hs' ht') hd

end Signed

namespace Homogeneous
open Erdos699.Seven.Jet Erdos699.Seven.Jet.Pack

private theorem aligned_check {L R P Q : Signed.Table} {U V : Form} {W : Terms}
    {n j D E B A h N : ℕ} {m axis : ℕ → ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hn : 2^N ≤ n) (ha : ∑ s ∈ Finset.range 8, axis s = A)
    (hf : Signed.Good L R D B m axis) (hg : Signed.Good P Q D B m axis)
    (hd : 0 < D) (hh : h+4 ≤ N)
    (hu : U.hom E) (hv : V.hom E) (hw : pureDegree W (D+E))
    (hb : 2^B * U.size + 2^B * V.size + (target W (D+E)).size < 2^h)
    (he : ((tables L R).lead D).val (2^h) 1 * U.val (2^h) 1 +
          ((tables P Q).lead D).val (2^h) 1 * V.val (2^h) 1 =
      (target W (D+E)).val (2^h) 1) :
    ∃ F : ℕ, 0 < F ∧ F ≤ (pairedPart n j axis * 2^B) * n^D ∧
      Covers j (n-j) (F * 210^(n*(A+A))) m := by
  have ht : (tables L R).size * U.size + (tables P Q).size * V.size +
      (target W (D+E)).size < 2^h := by
    apply Nat.lt_of_le_of_lt _ hb
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_right _ hf.2.2.1) (Nat.mul_le_mul_right _ hg.2.2.1)) _
  have hx : 2^h ≤ max (j-8) (n-j-j) := by
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    rw [pow_add] at h'
    have hy : 0 < 2^h := pow_pos (by decide) _
    have hz : (2:ℕ)^4 = 16 := by decide
    rw [hz] at h'
    have h0 := h'.trans hn
    clear h' hn
    omega
  have hne := nonzero (F:=tables L R) (G:=tables P Q) ⟨hf.1,hf.2.1⟩ ⟨hg.1,hg.2.1⟩
    hd hu hv hw ht he hx
  rcases hne with h|h
  · apply Signed.aligned_witness hij hj ha hf
    rw [horner_eval,horner_eval]
    intro e
    exact h (sub_eq_zero.mpr (congrArg Nat.cast e))
  apply Signed.aligned_witness hij hj ha hg
  rw [horner_eval,horner_eval]
  intro e
  exact h (sub_eq_zero.mpr (congrArg Nat.cast e))

end Homogeneous

namespace FlatThree.P87
open Homogeneous

theorem aligned_witness {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n) :
    ∃ F : ℕ, 0 < F ∧ F ≤ (pairedPart n j axis * 2^1585) * n^87 ∧
      Covers j (n-j) (F * 210^(n*(87+87))) m := by
  exact Homogeneous.aligned_check (U:=U) (V:=V) (W:=W) (E:=85) (A:=87) (h:=1822) (N:=100000000)
    hij hj hn (by decide +kernel) goodA goodB (by decide) (by decide)
    (by unfold Form.hom pureDegree; decide +kernel)
    (by unfold Form.hom pureDegree; decide +kernel)
    (by unfold pureDegree; decide +kernel) (by decide +kernel) packed

end FlatThree.P87
end Erdos699.Peaks.Eight
