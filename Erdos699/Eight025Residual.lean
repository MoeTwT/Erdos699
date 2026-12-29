module

public import Erdos699.EightTripleProfile
public import Erdos699.EightResidualBounds
import all Erdos699.EightTripleProfile
import all Erdos699.EightProductTree

/-!
# All fifteen subset estimates after removing the shared prime powers

At each peak we discard the largest exponent already visible in any
shift of the column index. The two triangular covers are evaluated
on this smaller vector. All 746 capped upper estimates descend to it.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Residual
open Slots Nine ShortSpan ShortSpan.Three

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 4500000

theorem valid_below {R : List Nine.Combine.Row} {x y : Quad} (hv : ProductTree.Valid R x)
    (h : y.LE x) : ProductTree.Valid R y :=
  fun r hr => (ProductTree.mono r h).trans_lt (hv r hr)

theorem lower87 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    {w : Quad} (hw : Quad.pack pos = w) (hs : (w.map FlatThree.P87.m).sum = 259) :
    182999683 ≤ (w.map FlatThree.P87.m).dot (vector n j pos) := by
  obtain ⟨F,hF,hb,hv⟩ := FlatThree.P87.witness hij hj (large hij hj hbad)
  have h := numerical (M:=444) (E:=183) (C:=5899) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [hw,hs] at h
  clear * - h
  omega

theorem lower118 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    {w : Quad} (hw : Quad.pack pos = w) (hs : (w.map TrimSeven.P118.m).sum = 382) :
    265999545 ≤ (w.map TrimSeven.P118.m).dot (vector n j pos) := by
  obtain ⟨F,hF,hb,hv⟩ := TrimSeven.P118.witness hij hj
  have h := numerical (M:=670) (E:=266) (C:=7396) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [hw,hs] at h
  clear * - h
  omega

theorem profile025 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hr : Three.placement (Quad.pack pos)) :
    ThreeBounds (vector n j pos) ∧ Profile (table (Quad.pack pos)) (vector n j pos) := by
  have hs : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad hs (hd 2) (hd 3) (hd 5) (hd 7)
  have hx := vector_le n j pos
  have hv := valid_below (OrdThree.valid hin) hx
  obtain ⟨ha,hb,hc,he⟩ := levels_max (by omega : 9 ≤ n)
  have hu : (vector n j pos).LE ⟨999999,999999,999999,999999⟩ :=
    ⟨hx.1.trans ha,hx.2.1.trans hb,hx.2.2.1.trans hc,hx.2.2.2.trans he⟩
  rcases hr with r|r|r <;> rw [r]
  · have h := (show 182998000 ≤ 182999683 by decide).trans (lower87 hij hj hbad ht hd r (by decide +kernel))
    exact profile2015 (Ord2015.bounds hv hu h) (Ord2015.subsets hv hu h)
  · have h := (show 182998000 ≤ 182999683 by decide).trans (lower87 hij hj hbad ht hd r (by decide +kernel))
    have k := (show 265998000 ≤ 265999545 by decide).trans (lower118 hij hj hbad ht hd r (by decide +kernel))
    exact profile5102 (Ord5102.bounds hv hu h k) (Ord5102.subsets hv hu h k)
  · have h := (show 182998000 ≤ 182999683 by decide).trans (lower87 hij hj hbad ht hd r (by decide +kernel))
    have k := (show 265998000 ≤ 265999545 by decide).trans (lower118 hij hj hbad ht hd r (by decide +kernel))
    exact profile1025 (Ord1025.bounds hv hu h k) (Ord1025.subsets hv hu h k)

end Erdos699.Peaks.Eight.Residual
