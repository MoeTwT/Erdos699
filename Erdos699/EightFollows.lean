module

public import Erdos699.EightFirst
public import Erdos699.EightFollowLinear
public import Erdos699.EightTwinned0021
public import Erdos699.EightTwinned2201
public import Erdos699.EightTwins
import all Erdos699.EightTwins

/-!
# Further exclusions with repeated positions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Follow
open Slots Nine Fourteen Finset

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

private theorem ruled2201 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨2,2,0,1⟩) : False := by
  have he : pos 2 = pos 3 :=
    (congrArg Quad.a hw).trans (congrArg Quad.b hw).symm
  have hs := Twins.same hij hj hbad ht hd (p:=2) (q:=3) (by decide) (by decide) (by decide) he
  have hp := pair2201 (large hij hj hbad) (by omega)
  obtain ⟨F,hF,hb,hv⟩ := P57x2201.witness hij hj
  have h := numerical (M:=174) (E:=52) (C:=1907) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [hw] at h
  change 52000000 ≤ 3 * low 9 1000000 n 2 + 3 * low 9 1000000 n 3 + 31 * low 9 1000000 n 5 + 34 * low 9 1000000 n 7 + 71 + 19 at h
  omega

private theorem ruled0021 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨0,0,2,1⟩) : False := by
  have he : pos 2 = pos 3 :=
    (congrArg Quad.a hw).trans (congrArg Quad.b hw).symm
  have hs := Twins.same hij hj hbad ht hd (p:=2) (q:=3) (by decide) (by decide) (by decide) he
  have hp := pair0021 (large hij hj hbad) (by omega)
  obtain ⟨F,hF,hb,hv⟩ := P57x0021.witness hij hj
  have h := numerical (M:=322) (E:=98) (C:=3654) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [hw] at h
  change 98000000 ≤ 16 * low 9 1000000 n 2 + 16 * low 9 1000000 n 3 + 49 * low 9 1000000 n 5 + 62 * low 9 1000000 n 7 + 143 + 36 at h
  omega

def excluded : List Quad := [
  ⟨2,2,0,1⟩, ⟨0,0,2,1⟩]

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (h : Quad.pack pos ∈ excluded) : False := by
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h|h
  · exact ruled2201 hij hj hbad ht hd h
  · exact ruled0021 hij hj hbad ht hd h

end Erdos699.Peaks.Eight.Follow
