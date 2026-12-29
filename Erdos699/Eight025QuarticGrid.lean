module

public import Erdos699.Eight025QuarticTrace
public import Erdos699.Eight025QuarticLocal
public import Erdos699.Eight025QuarticVanish
public import Erdos699.Eight025CubicTrace

/-!
# Four fully supported triples force a forbidden collinearity
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Cubic025 ShortSpan

set_option Elab.async false
set_option maxHeartbeats 320000

variable {n j : ℕ} {A B C D : Tri}

theorem quartic_grid (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (ha : Supported n j 3 A) (hb : Supported n j 4 B)
    (hc : Supported n j 6 C) (hd : Supported n j 7 D)
    (h1 : (first A B C D n j).natAbs ≤ 2^80*n^4)
    (h2 : (second A B C D n j).natAbs ≤ 2^80*n^4) : False := by
  have hf : first A B C D n j = 0 := by
    unfold first at h1 ⊢
    exact vanish (a:=0) (b:=beta B C D) (c:=alpha A B C D) hij hj hbad hr ha hb hc hd h1
  have hg : second A B C D n j = 0 := by
    unfold second at h2 ⊢
    exact vanish (a:=beta B C D) (b:=0) (c:= -gamma A B C D) hij hj hbad hr ha hb hc hd h2
  have hq := quotient_zero (n:=n) (j:=j) (A:=A) (B:=B) (C:=C) (D:=D) hij hj hf hg
  have hn : 3 ≤ n := by clear * - hij hj; omega
  have hj3 : 3 ≤ j := by clear * - hij; omega
  have root (s : ℕ) (hs : s ≤ 3) (hbig : 2^150 < Nat.gcd (n-3) (j-s)) :
      quotient A B C D 3 s = 0 := by
    refine Conic025.root_of_large (n:=n) (j:=j) (r:=3) (s:=s)
      (P:=quotient A B C D n j) (Q:=quotient A B C D 3 s) hq
      (quotient_dvd (n:=n) (j:=j) (s:=s) A B C D hn (hs.trans hj3)) ?_
    exact (quotient_small ha.1 hb.1 hc.1 hd.1 hs).trans_lt
      (lt_trans (by decide : 2^100 < 2^150) hbig)
  have hA := ha.1
  unfold Tri.good at hA
  have htr := quotient_trace (A:=A) (B:=B) (C:=C) (D:=D) ha.1
    (root A.a (hA.1.le.trans (hA.2.1.le.trans hA.2.2)) ha.2.1)
    (root A.b (hA.2.1.le.trans hA.2.2) ha.2.2.1) (root A.c hA.2.2 ha.2.2.2.1)
  rcases htr with h|h|h
  · exact trace_absurd hij hj hbad hr (show ordering 3 4 6 7 from Or.inl ⟨rfl,rfl,rfl,rfl⟩) ha hb hc h
  · exact trace_absurd hij hj hbad hr (show ordering 3 4 7 6 from Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩)) ha hb hd h
  exact trace_absurd hij hj hbad hr (show ordering 3 6 7 4 from Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩))) ha hc hd h

end Erdos699.Peaks.Eight.Quartic025
