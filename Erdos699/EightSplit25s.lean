module

public import Erdos699.EightCross106
public import Erdos699.EightFirst
public import Erdos699.EightSplit25Linear
public import Erdos699.EightTwins
import all Erdos699.EightTwins

/-!
# Further exclusions with repeated positions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Split25
open Slots Nine Fourteen Finset

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

private theorem ruled0212 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨0,2,1,2⟩) : False := by
  have he : pos 3 = pos 7 :=
    (congrArg Quad.b hw).trans (congrArg Quad.d hw).symm
  have hs := Twins.same hij hj hbad ht hd (p:=3) (q:=7) (by decide) (by decide) (by decide) he
  have hp := pair0212 (large hij hj hbad) (by omega)
  obtain ⟨F,hF,hb,hv⟩ := P106.witness hij hj (large hij hj hbad)
  have h := numerical (M:=409) (E:=139) (C:=5020) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [hw] at h
  change 139000000 ≤ 76 * low 9 1000000 n 2 + 25 * low 9 1000000 n 3 + 71 * low 9 1000000 n 5 + 25 * low 9 1000000 n 7 + 197 + 50 at h
  omega

private theorem ruled1202 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨1,2,0,2⟩) : False := by
  have he : pos 3 = pos 7 :=
    (congrArg Quad.b hw).trans (congrArg Quad.d hw).symm
  have hs := Twins.same hij hj hbad ht hd (p:=3) (q:=7) (by decide) (by decide) (by decide) he
  have hp := pair1202 (large hij hj hbad) (by omega)
  obtain ⟨F,hF,hb,hv⟩ := P106.witness hij hj (large hij hj hbad)
  have h := numerical (M:=409) (E:=139) (C:=5020) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [hw] at h
  change 139000000 ≤ 71 * low 9 1000000 n 2 + 25 * low 9 1000000 n 3 + 76 * low 9 1000000 n 5 + 25 * low 9 1000000 n 7 + 197 + 50 at h
  omega

def excluded : List Quad := [
  ⟨0,2,1,2⟩, ⟨1,2,0,2⟩]

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (h : Quad.pack pos ∈ excluded) : False := by
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h|h
  · exact ruled0212 hij hj hbad ht hd h
  · exact ruled1202 hij hj hbad ht hd h

end Erdos699.Peaks.Eight.Split25
