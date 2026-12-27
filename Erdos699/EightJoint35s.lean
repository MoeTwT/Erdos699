module

public import Erdos699.EightFirst
public import Erdos699.EightJoint35Linear
public import Erdos699.EightPoly110
public import Erdos699.EightPoly124
public import Erdos699.EightTwins
import all Erdos699.EightTwins

/-!
# Further exclusions with repeated positions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Joint35
open Slots Nine Fourteen Finset

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

private theorem ruled1201 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨1,2,0,1⟩) : False := by
  have he : pos 2 = pos 7 :=
    (congrArg Quad.a hw).trans (congrArg Quad.d hw).symm
  have hs := Twins.same hij hj hbad ht hd (p:=2) (q:=7) (by decide) (by decide) (by decide) he
  have hp := pair1201 (large hij hj hbad) (by omega)
  obtain ⟨F,hF,hb,hv⟩ := P110.witness hij hj
  have h := numerical (M:=378) (E:=110) (C:=4635) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [hw] at h
  change 110000000 ≤ 24 * low 9 1000000 n 2 + 63 * low 9 1000000 n 3 + 55 * low 9 1000000 n 5 + 24 * low 9 1000000 n 7 + 166 + 46 at h
  omega

private theorem ruled0210 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨0,2,1,0⟩) : False := by
  have he : pos 2 = pos 7 :=
    (congrArg Quad.a hw).trans (congrArg Quad.d hw).symm
  have hs := Twins.same hij hj hbad ht hd (p:=2) (q:=7) (by decide) (by decide) (by decide) he
  have hp := pair0210 (large hij hj hbad) (by omega)
  obtain ⟨F,hF,hb,hv⟩ := P124.witness hij hj
  have h := numerical (M:=449) (E:=127) (C:=5719) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [hw] at h
  change 127000000 ≤ 24 * low 9 1000000 n 2 + 77 * low 9 1000000 n 3 + 65 * low 9 1000000 n 5 + 24 * low 9 1000000 n 7 + 190 + 57 at h
  omega

def excluded : List Quad := [
  ⟨1,2,0,1⟩, ⟨0,2,1,0⟩]

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (h : Quad.pack pos ∈ excluded) : False := by
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h|h
  · exact ruled1201 hij hj hbad ht hd h
  · exact ruled0210 hij hj hbad ht hd h

end Erdos699.Peaks.Eight.Joint35
