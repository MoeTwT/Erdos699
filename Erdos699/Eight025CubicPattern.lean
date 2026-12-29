module

public import Erdos699.Eight025CubicTest

/-!
# Classifying the root triples

The only possibilities contain a common label on the line Y=0,
Y=X, Y=1 or Y=X−1. The last two choices also use the given root
on row one. The check never enumerates n or j.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Cubic025

set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 40000

def Tri.hit (A : Tri) (x : ℤ) : Prop := x = A.a ∨ x = A.b ∨ x = A.c

instance (A : Tri) (x : ℤ) : Decidable (A.hit x) := by unfold Tri.hit; infer_instance

def marks (t u v : ℤ) (A B C : Tri) (z : ℕ) : Prop :=
  (A.hit 0 ∧ B.hit 0 ∧ C.hit 0) ∨
  (A.hit t ∧ B.hit u ∧ C.hit v) ∨
  (z = 1 ∧ A.hit 1 ∧ B.hit 1 ∧ C.hit 1) ∨
  (z = 0 ∧ A.hit (t-1) ∧ B.hit (u-1) ∧ C.hit (v-1))

instance (t u v : ℤ) (A B C : Tri) (z : ℕ) : Decidable (marks t u v A B C z) := by
  unfold marks
  infer_instance

private def triples (t : ℕ) (p : Tri → Bool) : Bool :=
  (List.range (t+1)).all fun c =>
  (List.range c).all fun b =>
  (List.range b).all fun a => p ⟨a,b,c⟩

private theorem use_triples {t : ℕ} {p : Tri → Bool} (h : triples t p = true)
    {A : Tri} (ha : A.good t) : p A = true := by
  simp only [triples,List.all_eq_true,List.mem_range] at h
  exact h A.c (Nat.lt_succ_of_le ha.2.2) A.b ha.2.1 A.a ha.1

private def probe (t u v w : ℕ) : Bool :=
  triples t fun A => triples u fun B => triples v fun C =>
    decide (trace t u v A B C ≠ 0) ||
    ((List.range 2).all fun z =>
      decide (marks t u v A B C z) || decide (test t u v A B C 1 z ≠ 0) ||
      ((List.range (w+1)).all fun f =>
        decide (test t u v A B C w f ≠ 0) ||
        ((List.range f).all fun e => decide (test t u v A B C w e ≠ 0))))

private theorem probe346 : probe 3 4 6 7 = true := by decide +kernel
private theorem probe347 : probe 3 4 7 6 = true := by decide +kernel
private theorem probe367 : probe 3 6 7 4 = true := by decide +kernel
private theorem probe467 : probe 4 6 7 3 = true := by decide +kernel
private theorem probe364 : probe 3 6 4 7 = true := by decide +kernel
private theorem probe374 : probe 3 7 4 6 = true := by decide +kernel
private theorem probe376 : probe 3 7 6 4 = true := by decide +kernel
private theorem probe463 : probe 4 6 3 7 = true := by decide +kernel
private theorem probe473 : probe 4 7 3 6 = true := by decide +kernel
private theorem probe476 : probe 4 7 6 3 = true := by decide +kernel
private theorem probe673 : probe 6 7 3 4 = true := by decide +kernel
private theorem probe674 : probe 6 7 4 3 = true := by decide +kernel

private theorem checked {t u v w : ℕ} (ho : ordering t u v w) : probe t u v w = true := by
  rcases ho with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact probe346
  · exact probe347
  · exact probe367
  · exact probe467
  · exact probe364
  · exact probe374
  · exact probe376
  · exact probe463
  · exact probe473
  · exact probe476
  · exact probe673
  · exact probe674

theorem pattern {t u v w z e f : ℕ} {A B C : Tri}
    (ho : ordering t u v w) (ha : A.good t) (hb : B.good u) (hc : C.good v)
    (hef : e < f) (hf : f ≤ w) (hz : z ≤ 1) (htr : trace t u v A B C = 0)
    (h1 : test t u v A B C 1 z = 0) (he' : test t u v A B C w e = 0)
    (hf' : test t u v A B C w f = 0) : marks t u v A B C z := by
  have h := use_triples (use_triples (use_triples (checked ho) ha) hb) hc
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  have h' := (h.resolve_left (fun he => he htr)) z (Nat.lt_succ_of_le hz)
  rcases h' with (h'|h')|h'
  · exact h'
  · exact False.elim (h' h1)
  · exact False.elim (((h' f (Nat.lt_succ_of_le hf)).resolve_left
      (fun h0 => h0 hf')) e hef he')

end Erdos699.Peaks.Eight.Cubic025
