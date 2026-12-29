module

public import Erdos699.EightSoloTrace
public import Erdos699.Eight025QuarticAbsurd

/-!
# Four rows cannot all be supported on three large marks

The two quartics and their divided difference have the same coefficients
as in the exact-support test. Only the arithmetic forcing step changes.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset ShortSpan Cubic025 Quartic025

set_option Elab.async false
set_option maxHeartbeats 2400000

variable {n j : ℕ} {A B C D : Tri} {a b c : ℤ}

private theorem vanishes (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (ha : Covers n j 3 A) (hb : Covers n j 4 B)
    (hc : Covers n j 6 C) (hd : Covers n j 7 D)
    (hu : (Quartic025.F A B C D a b c n j).natAbs ≤ 2^80*n^4) : Quartic025.F A B C D a b c n j = 0 := by
  let P := Quartic025.F A B C D a b c
  have pay (t x : ℕ) (ht : t < 8) (hx : x ≤ t) (h : P t x = 0) :
      Nat.gcd (n-t) (j-x) ∣ (P n j).natAbs := by
    have hdiv := Quartic025.grid_dvd (A:=A) (B:=B) (C:=C) (D:=D) (a:=a) (b:=b) (c:=c)
      (by omega : t ≤ n) (by omega : x ≤ j)
    change ((Nat.gcd (n-t) (j-x) : ℕ) : ℤ) ∣ P n j - P t x at hdiv
    rw [h, sub_zero] at hdiv
    exact Int.natAbs_dvd_natAbs.mpr hdiv
  have row {t : ℕ} {T : Tri} (ht : t < 8) (hs : Covers n j t T)
      (h : ∀ x ∈ ({T.a,T.b,T.c} : Finset ℕ), P t x = 0) :
      n-t ∣ 420*(loss n j*(P n j).natAbs) := by
    obtain ⟨⟨_,_,_⟩,_,_,_,hs'⟩ := hs
    exact hs' _ (pay t T.a ht (by omega) (h _ (by simp)))
      (pay t T.b ht (by omega) (h _ (by simp))) (pay t T.c ht (by omega) (h _ (by simp)))
  apply Int.natAbs_eq_zero.mp
  refine quartic_budget (by omega) (big_origin hij hj hbad hr) ?_ ?_ hu
  · intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · apply row (by decide) ha
      intro x hx
      simp [P, Quartic025.F, raw, R, L, Tri.root x hx]
    · apply row (by decide) hb
      intro x hx
      simp [P, Quartic025.F, raw, R, L, Tri.root x hx]
    · apply row (by decide) hc
      intro x hx
      simp [P, Quartic025.F, raw, R, L, Tri.root x hx]
    apply row (by decide) hd
    intro x hx
    simp [P, Quartic025.F, raw, R, L, Tri.root x hx]
  exact pay 0 0 (by decide) (by decide) (by
    change Quartic025.F A B C D a b c 0 0 = 0
    rw [Quartic025.F, show R 0 = 504 by decide, mul_comm, sub_self])

private theorem grid (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (ha : Covers n j 3 A) (hb : Covers n j 4 B)
    (hc : Covers n j 6 C) (hd : Covers n j 7 D)
    (h1 : (first A B C D n j).natAbs ≤ 2^80*n^4)
    (h2 : (second A B C D n j).natAbs ≤ 2^80*n^4) : False := by
  have hf : first A B C D n j = 0 := by
    unfold first at h1 ⊢
    exact vanishes (a:=0) (b:=beta B C D) (c:=alpha A B C D) hij hj hbad hr ha hb hc hd h1
  have hg : second A B C D n j = 0 := by
    unfold second at h2 ⊢
    exact vanishes (a:=beta B C D) (b:=0) (c:= -gamma A B C D) hij hj hbad hr ha hb hc hd h2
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
  · exact collinear_absurd hij hj hbad hr (show ordering 3 4 6 7 from Or.inl ⟨rfl,rfl,rfl,rfl⟩) ha hb hc h
  · exact collinear_absurd hij hj hbad hr (show ordering 3 4 7 6 from Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩)) ha hb hd h
  exact collinear_absurd hij hj hbad hr (show ordering 3 6 7 4 from Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩))) ha hc hd h

theorem four_absurd {n j : ℕ} {A B C D : Tri} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (ha : Covers n j 3 A) (hb : Covers n j 4 B)
    (hc : Covers n j 6 C) (hd : Covers n j 7 D) : False :=
  grid hij hj hbad hr ha hb hc hd
    (first_bound hij hj ha.1 hb.1 hc.1 hd.1)
    (second_bound hij hj ha.1 hb.1 hc.1 hd.1)

end Erdos699.Peaks.Eight.Solo
