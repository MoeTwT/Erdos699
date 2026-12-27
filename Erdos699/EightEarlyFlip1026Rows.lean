module

public import Erdos699.EightEarlyFlip1026Part0
public import Erdos699.EightEarlyFlip1026Part1
public import Erdos699.EightEarlyFlip1026Part2
public import Erdos699.EightEarlyFlip1026Tree

/-!
# Combining all upper bounds for position pattern 1026
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Flip1026
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem valid {n : ℕ} (hn : JointSlots.Input n ⟨1,0,2,6⟩) :
    ProductTree.Valid rows (levels n) := by
  unfold ProductTree.Valid rows
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨Part0.bound0 hn,
    Part0.bound1 hn,
    Part0.bound2 hn,
    Part0.bound3 hn,
    Part0.bound4 hn,
    Part0.bound5 hn,
    Part0.bound6 hn,
    Part0.bound7 hn,
    Part0.bound8 hn,
    Part0.bound9 hn,
    Part0.bound10 hn,
    Part1.bound11 hn,
    Part1.bound12 hn,
    Part1.bound13 hn,
    Part1.bound14 hn,
    Part1.bound15 hn,
    Part1.bound16 hn,
    Part1.bound17 hn,
    Part1.bound18 hn,
    Part1.bound19 hn,
    Part1.bound20 hn,
    Part1.bound21 hn,
    Part2.bound22 hn,
    Part2.bound23 hn,
    Part2.bound24 hn,
    Part2.bound25 hn,
    Part2.bound26 hn,
    Part2.bound27 hn,
    Part2.bound28 hn,
    Part2.bound29 hn,
    Part2.bound30 hn,
    Part2.bound31 hn,
    Part2.bound32 hn, fun _ => trivial⟩

theorem bound {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    (h2 : top n 8 2 ∣ n-1) (h3 : top n 8 3 ∣ n-0)
    (h5 : top n 8 5 ∣ n-2) (h7 : top n 8 7 ∣ n-6) :
    Quad.dot ⟨141,199,128,55⟩ (levels n) < 379999000 := by
  apply upper (by omega : 9 ≤ n)
  exact valid (JointSlots.input hij hj hbad (by decide) h2 h3 h5 h7)

end Erdos699.Peaks.Eight.Flip1026
