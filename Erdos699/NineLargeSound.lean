module

public import Erdos699.NineSteps
public import Erdos699.FourteenSound
import all Erdos699.FourteenSound

/-!
# A complete graph of pairwise obstructions

On [2^a, 2^b) at most one of the four peaks exceeds 2^⌊5a/9⌋.
The product of the four peaks therefore has cube at most n⁸.
-/

@[expose] public section
namespace Erdos699.Peaks.NineLarge
open Finset

private theorem four {n t A B C D : ℕ} (ha : A ≤ n) (hb : B ≤ n) (hc : C ≤ n) (hd : D ≤ n)
    (hba : B ≤ t ∨ A ≤ t) (hca : C ≤ t ∨ A ≤ t) (hda : D ≤ t ∨ A ≤ t)
    (hcb : C ≤ t ∨ B ≤ t) (hdb : D ≤ t ∨ B ≤ t) (hdc : D ≤ t ∨ C ≤ t) :
    A * (B * (C * D)) ≤ n * t ^ 3 := by
  have hh {x y z w : ℕ} (h : x ≤ n) (hy : y ≤ t) (hz : z ≤ t) (hw : w ≤ t) :
      x * (y * (z * w)) ≤ n * t ^ 3 := by
    rw [pow_succ',sq]
    exact Nat.mul_le_mul h (Nat.mul_le_mul hy (Nat.mul_le_mul hz hw))
  by_cases h : A ≤ t
  · by_cases h' : B ≤ t
    · rcases hdc with hd' | hc'
      · exact (show A * (B * (C * D)) = C * (A * (B * D)) by ac_rfl).trans_le (hh hc h h' hd')
      · exact (show A * (B * (C * D)) = D * (A * (B * C)) by ac_rfl).trans_le (hh hd h h' hc')
    · exact (mul_left_comm A B (C*D)).trans_le
        (hh hb h (hcb.resolve_right h') (hdb.resolve_right h'))
  · exact hh ha (hba.resolve_right h) (hca.resolve_right h) (hda.resolve_right h)

theorem step_bound {a b n : ℕ} (hc : ok a b = true) (hn : 14 ≤ n) (ha : 2^a ≤ n)
    (hb : n < 2^b) : (NineCRT.total n 9)^3 ≤ n^8 := by
  let t := 5*a/9
  have bound {p q : ℕ} (h : test a b p q = true) :
      NineCRT.peak n p ≤ 2^t ∨ NineCRT.peak n q ≤ 2^t :=
    FourteenCRT.pair_sound hn hb h
  simp only [ok, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨h32,h52⟩,h72⟩,h53⟩,h73⟩,h75⟩ := hc
  have hU : NineCRT.total n 9 ≤ n * (2^t)^3 := by
    rw [NineCRT.total, show indices 9 = {2,3,5,7} by decide +kernel]
    simp only [prod_insert (by decide : (2:ℕ) ∉ ({3,5,7} : Finset ℕ)),
      prod_insert (by decide : (3:ℕ) ∉ ({5,7} : Finset ℕ)),
      prod_insert (by decide : (5:ℕ) ∉ ({7} : Finset ℕ)), prod_singleton]
    exact four (NineCRT.peak_le hn _) (NineCRT.peak_le hn _)
      (NineCRT.peak_le hn _) (NineCRT.peak_le hn _) (bound h32) (bound h52)
      (bound h72) (bound h53) (bound h73) (bound h75)
  have hw : 2^(t*3*3) ≤ n^5 := by
    calc
      _ ≤ 2^(a*5) := Nat.pow_le_pow_right (by decide) (by unfold t; omega)
      _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left ha _
  calc
    _ ≤ (n * (2^t)^3)^3 := Nat.pow_le_pow_left hU _
    _ = n^3 * 2^(t*3*3) := by rw [mul_pow, ← pow_mul, ← pow_mul, ← Nat.mul_assoc]
    _ ≤ n^3 * n^5 := Nat.mul_le_mul_left _ hw
    _ = _ := by rw [← pow_add]

theorem Chain.bound {a b n : ℕ} (hc : Chain a b) (hn : 14 ≤ n) (ha : 2^a ≤ n)
    (hb : n < 2^b) : (NineCRT.total n 9)^3 ≤ n^8 := by
  induction hc with
  | step h => exact step_bound h hn ha hb
  | @join x y z _ _ h₁ h₂ =>
    rcases lt_or_ge n (2^y) with hy | hy
    · exact h₁ ha hy
    · exact h₂ hy hb

end Erdos699.Peaks.NineLarge
