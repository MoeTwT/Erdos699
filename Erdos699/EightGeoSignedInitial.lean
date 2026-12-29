module

public import Erdos699.EightGeoSignedCore
public import Erdos699.EightEarlyFlatThreePoly87
public import Erdos699.EightEarlyTrimSevenPoly118
import all Erdos699.EightEarlyFlatThreePoly87
import all Erdos699.EightEarlyTrimSevenPoly118
import all Erdos699.NineJet
import all Erdos699.FourteenJet

/-!
# Nonzero equations from the degree 87 and 118 interpolation tables

The leading forms force one member of the signed pair to be nonzero.
For the positive table, the constant coefficient already suffices.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open Erdos699.Seven Erdos699.Seven.Jet.Pack Homogeneous
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private theorem signed_pair {L R P Q : Signed.Table} {U V : Form} {W : Terms}
    {n j D E B h N : ℕ} {m axis : ℕ → ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hn : 2^N ≤ n)
    (hf : Signed.Good L R D B m axis) (hg : Signed.Good P Q D B m axis)
    (hd : 0 < D) (hh : h+4 ≤ N)
    (hu : U.hom E) (hv : V.hom E) (hw : pureDegree W (D+E))
    (hb : 2^B * U.size + 2^B * V.size + (target W (D+E)).size < 2^h)
    (he : ((tables L R).lead D).val (2^h) 1 * U.val (2^h) 1 +
          ((tables P Q).lead D).val (2^h) 1 * V.val (2^h) 1 =
      (target W (D+E)).val (2^h) 1) :
    WitnessAt n j D m axis := by
  have ht : (tables L R).size * U.size + (tables P Q).size * V.size +
      (target W (D+E)).size < 2^h := by
    apply Nat.lt_of_le_of_lt _ hb
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_right _ hf.2.2.1) (Nat.mul_le_mul_right _ hg.2.2.1)) _
  have hx : 2^h ≤ max (j-8) (n-j-j) := by
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    rw [pow_add] at h'
    have hy : 0 < 2^h := pow_pos (by decide) _
    rw [show (2:ℕ)^4 = 16 by decide] at h'
    have h0 := h'.trans hn
    clear h' hn
    omega
  have hne := Homogeneous.nonzero (F:=tables L R) (G:=tables P Q) ⟨hf.1,hf.2.1⟩
    ⟨hg.1,hg.2.1⟩ hd hu hv hw ht he hx
  rcases hne with h|h
  · apply witness_of_signed hij hj hf
    rw [horner_eval,horner_eval]
    intro e
    exact h (sub_eq_zero.mpr (congrArg Nat.cast e))
  apply witness_of_signed hij hj hg
  rw [horner_eval,horner_eval]
  intro e
  exact h (sub_eq_zero.mpr (congrArg Nat.cast e))

open Nine.Interpolation in
private theorem positive {n j D B h : ℕ} {m axis : ℕ → ℕ} {L : Signed.Table}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hf : fits D L = true) (hw : Nine.Interpolation.total L ≤ 2^B) (hp : 0 < ((L.headD []).headD 0))
    (hh : 4 ≤ h) (hb : 2^B * 14^D < 2^h)
    (hr : ∀ s : ℕ, s < 8 → row L h m axis s = true) :
    WitnessAt n j D m axis := by
  have hd := fitsDegree hf
  have hw' : Jet.weight (terms L) ≤ 2^B := (sumWeight L).trans_le hw
  have hgood : Signed.Good L [] D B m axis := by
    refine ⟨hd, ?_, ?_, ?_⟩
    · simp [Jet.degree, terms]
    · simpa [terms,Jet.weight] using hw'
    intro s t hst i j hij'
    have hs := hr s (by omega)
    simp only [row, List.all_eq_true, List.mem_range] at hs
    have hu := hs t (by omega)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hu
    rcases hu with hz | hz
    · omega
    exact valid_dense hd ((Nat.mul_le_mul_right _ hw').trans_lt hb) (by omega) hh hz i j hij'
  apply witness_of_signed hij hj hgood
  exact Nat.ne_of_gt (hp.trans_le (head_le_horner _ _ _))

open FlatThree.P87 in
theorem signed87 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n) :
    WitnessAt n j 87 FlatThree.P87.m FlatThree.P87.axis := by
  exact signed_pair (U:=U) (V:=V) (W:=W) (E:=85) (h:=1822) (N:=100000000)
    hij hj hn goodA goodB (by decide) (by decide)
    (by unfold Form.hom pureDegree; decide +kernel)
    (by unfold Form.hom pureDegree; decide +kernel)
    (by unfold pureDegree; decide +kernel) (by decide +kernel) packed

open TrimSeven.P118 in
theorem signed118 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2) :
    WitnessAt n j 118 TrimSeven.P118.m TrimSeven.P118.axis :=
  positive (L:=data) (D:=118) (B:=887) (h:=1337) (axis:=axis) (m:=m)
    hij hj (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) all_rows

end Erdos699.Peaks.Eight.Quint.Geo
