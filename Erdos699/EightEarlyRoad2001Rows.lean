module

public import Erdos699.EightEarlyRoad2001Part0
public import Erdos699.EightEarlyRoad2001Part1
public import Erdos699.EightEarlyRoad2001Tree
public import Erdos699.EightRoad2001Mid
public import Erdos699.EightRoad2001Strength

/-!
# The capped inequalities for position pattern 2001
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Road2001
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem valid {n : ℕ} (hn : Facts n 3 5)
    (d2 : top n 9 2 ∣ n-2) (d3 : top n 9 3 ∣ n-0)
    (d5 : top n 9 5 ∣ n-0) (d7 : top n 9 7 ∣ n-1) :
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
    Part1.bound7 hn,
    Part1.bound8 hn,
    Part1.bound9 hn,
    Part1.bound10 hn,
    Part1.bound11 hn,
    Part1.bound12 hn,
    Part1.bound13 hn,
    bound14 hn,
    bound15 hn,
    bound16 hn,
    bound17 hn,
    bound18 hn,
    bound19 hn,
    bound20 hn,
    bound21 hn d2 d3 d5 d7,
    bound22 hn d2 d3 d5 d7,
    bound23 hn d2 d3 d5 d7,
    bound24 hn d2 d3 d5 d7,
    bound25 hn d2 d3 d5 d7,
    bound26 hn d2 d3 d5 d7,
    bound27 hn d2 d3 d5 d7,
    bound28 hn d2 d3 d5 d7, fun _ => trivial⟩

theorem bound {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ r, pos r < 8) (hd : ∀ r, top n 8 r ∣ n-pos r)
    (hw : Quad.pack pos = ⟨2,0,0,1⟩) :
    Quad.dot ⟨99,57,57,125⟩ (levels n) < 223999000 := by
  have e2 : pos 2 = 2 := congrArg Quad.a hw
  have e3 : pos 3 = 0 := congrArg Quad.b hw
  have e5 : pos 5 = 0 := congrArg Quad.c hw
  have e7 : pos 7 = 1 := congrArg Quad.d hw
  have hq (r : ℕ) (hr : r ∈ indices 8) : top n 9 r ∣ n-pos r :=
    ninth_dvd hij hj hbad hr (ht r) (hd r)
  have hf := facts hij hj hbad ht hd (p:=3) (q:=5) (by decide) (by decide)
    (by decide) (e3.trans e5.symm)
  apply upper (by omega : 9 ≤ n)
  refine valid hf ?_ ?_ ?_ ?_
  · have h := hq 2 (by decide)
    rwa [e2] at h
  · have h := hq 3 (by decide)
    rwa [e3] at h
  · have h := hq 5 (by decide)
    rwa [e5] at h
  · have h := hq 7 (by decide)
    rwa [e7] at h

end Erdos699.Peaks.Eight.Road2001
