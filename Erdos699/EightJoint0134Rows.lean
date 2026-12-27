module

public import Erdos699.EightJoint0134Part0
public import Erdos699.EightJoint0134Part1
public import Erdos699.EightJoint0134Part2
public import Erdos699.EightJoint0134Part3
public import Erdos699.EightJoint0134Tree

/-!
# Combining all upper bounds for position pattern 0134
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Joint0134
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem valid {n : ℕ} (hn : JointSlots.Input n ⟨0,1,3,4⟩) :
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
    Part0.bound11 hn,
    Part0.bound12 hn,
    Part0.bound13 hn,
    Part0.bound14 hn,
    Part1.bound15 hn,
    Part1.bound16 hn,
    Part1.bound17 hn,
    Part1.bound18 hn,
    Part1.bound19 hn,
    Part1.bound20 hn,
    Part1.bound21 hn,
    Part1.bound22 hn,
    Part1.bound23 hn,
    Part1.bound24 hn,
    Part1.bound25 hn,
    Part1.bound26 hn,
    Part1.bound27 hn,
    Part1.bound28 hn,
    Part1.bound29 hn,
    Part2.bound30 hn,
    Part2.bound31 hn,
    Part2.bound32 hn,
    Part2.bound33 hn,
    Part2.bound34 hn,
    Part2.bound35 hn,
    Part2.bound36 hn,
    Part2.bound37 hn,
    Part2.bound38 hn,
    Part2.bound39 hn,
    Part2.bound40 hn,
    Part2.bound41 hn,
    Part2.bound42 hn,
    Part2.bound43 hn,
    Part2.bound44 hn,
    Part3.bound45 hn,
    Part3.bound46 hn,
    Part3.bound47 hn,
    Part3.bound48 hn,
    Part3.bound49 hn,
    Part3.bound50 hn,
    Part3.bound51 hn,
    Part3.bound52 hn,
    Part3.bound53 hn,
    Part3.bound54 hn,
    Part3.bound55 hn,
    Part3.bound56 hn,
    Part3.bound57 hn,
    Part3.bound58 hn,
    Part3.bound59 hn, fun _ => trivial⟩

theorem bound {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    (h2 : top n 8 2 ∣ n-0) (h3 : top n 8 3 ∣ n-1)
    (h5 : top n 8 5 ∣ n-3) (h7 : top n 8 7 ∣ n-4) :
    Quad.dot ⟨89,76,52,38⟩ (levels n) < 185999000 := by
  apply upper (by omega : 9 ≤ n)
  exact valid (JointSlots.input hij hj hbad (by decide) h2 h3 h5 h7)

end Erdos699.Peaks.Eight.Joint0134
