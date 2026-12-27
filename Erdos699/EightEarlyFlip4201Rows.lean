module

public import Erdos699.EightEarlyFlip4201Part0
public import Erdos699.EightEarlyFlip4201Part1
public import Erdos699.EightEarlyFlip4201Part2
public import Erdos699.EightEarlyFlip4201Part3
public import Erdos699.EightEarlyFlip4201Part4
public import Erdos699.EightEarlyFlip4201Part5
public import Erdos699.EightEarlyFlip4201Part6
public import Erdos699.EightEarlyFlip4201Part7
public import Erdos699.EightEarlyFlip4201Tree

/-!
# Combining all upper bounds for position pattern 4201
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Flip4201
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem valid {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) :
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
    Part1.bound13 hn,
    Part1.bound14 hn,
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
    Part2.bound26 hn,
    Part2.bound27 hn,
    Part2.bound28 hn,
    Part2.bound29 hn,
    Part2.bound30 hn,
    Part2.bound31 hn,
    Part2.bound32 hn,
    Part2.bound33 hn,
    Part2.bound34 hn,
    Part2.bound35 hn,
    Part2.bound36 hn,
    Part2.bound37 hn,
    Part2.bound38 hn,
    Part3.bound39 hn,
    Part3.bound40 hn,
    Part3.bound41 hn,
    Part3.bound42 hn,
    Part3.bound43 hn,
    Part3.bound44 hn,
    Part3.bound45 hn,
    Part3.bound46 hn,
    Part3.bound47 hn,
    Part3.bound48 hn,
    Part3.bound49 hn,
    Part3.bound50 hn,
    Part3.bound51 hn,
    Part4.bound52 hn,
    Part4.bound53 hn,
    Part4.bound54 hn,
    Part4.bound55 hn,
    Part4.bound56 hn,
    Part4.bound57 hn,
    Part4.bound58 hn,
    Part4.bound59 hn,
    Part4.bound60 hn,
    Part4.bound61 hn,
    Part4.bound62 hn,
    Part4.bound63 hn,
    Part4.bound64 hn,
    Part5.bound65 hn,
    Part5.bound66 hn,
    Part5.bound67 hn,
    Part5.bound68 hn,
    Part5.bound69 hn,
    Part5.bound70 hn,
    Part5.bound71 hn,
    Part5.bound72 hn,
    Part5.bound73 hn,
    Part5.bound74 hn,
    Part5.bound75 hn,
    Part5.bound76 hn,
    Part5.bound77 hn,
    Part6.bound78 hn,
    Part6.bound79 hn,
    Part6.bound80 hn,
    Part6.bound81 hn,
    Part6.bound82 hn,
    Part6.bound83 hn,
    Part6.bound84 hn,
    Part6.bound85 hn,
    Part6.bound86 hn,
    Part6.bound87 hn,
    Part6.bound88 hn,
    Part6.bound89 hn,
    Part6.bound90 hn,
    Part7.bound91 hn,
    Part7.bound92 hn,
    Part7.bound93 hn,
    Part7.bound94 hn,
    Part7.bound95 hn,
    Part7.bound96 hn,
    Part7.bound97 hn, fun _ => trivial⟩

theorem bound {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    (h2 : top n 8 2 ∣ n-4) (h3 : top n 8 3 ∣ n-2)
    (h5 : top n 8 5 ∣ n-0) (h7 : top n 8 7 ∣ n-1) :
    Quad.dot ⟨77,115,168,134⟩ (levels n) < 339999000 := by
  apply upper (by omega : 9 ≤ n)
  exact valid (JointSlots.input hij hj hbad (by decide) h2 h3 h5 h7)

end Erdos699.Peaks.Eight.Flip4201
