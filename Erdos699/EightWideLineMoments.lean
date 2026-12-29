module

public import Erdos699.EightWideLineRoot
public import Erdos699.EightWideLineParallel
import Mathlib.Tactic.Ring

/-!
# Polynomial identities for saturated sections

For any parallel family the same scalar normalizes the split restrictions.
The first and second power sums of the roots, with repetitions, are affine
and quadratic after multiplication by the scalar and its square.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Wide
open Finset MvPolynomial Line

set_option Elab.async false
set_option maxHeartbeats 1600000

variable {F : Biv} {d : ℕ}

def first (T : Finset ℕ) (m : ℕ → ℕ) : ℕ := ∑ t ∈ T, m t*t
def second (T : Finset ℕ) (m : ℕ → ℕ) : ℕ := ∑ t ∈ T, m t*t^2

def splitValue (T : Finset ℕ) (m : ℕ → ℕ) (z : ℤ) : ℤ :=
  ∏ t ∈ T, (z-(t:ℤ))^(m t)

def sectionData (A B C D E G b : ℤ) (T : Finset ℕ) (m : ℕ → ℕ) : Prop :=
  A ≠ 0 ∧ (first T m:ℤ)*A = B+b*C ∧ (second T m:ℤ)*A^2 = D+b*E+b^2*G

private theorem equations {T : Finset ℕ} {m : ℕ → ℕ} {A B C D E G b : ℤ}
    (hd : 2 ≤ d) (hs : ∑ t ∈ T, m t = d) (ha : A ≠ 0)
    (h1 : A * (factors T m).coeff (d-1) = B+b*C)
    (h2 : A * (factors T m).coeff (d-2) = D+b*E+b^2*G) :
    sectionData A (-B) (-C) (B^2-2*A*D) (2*B*C-2*A*E) (C^2-2*A*G) b T m := by
  obtain ⟨u,v⟩ := factors_coefficients T m hd hs
  have e : (first T m:ℤ)*A = -(B+b*C) := by
    rw [u] at h1
    rw [first,Nat.cast_sum,← h1]
    simp only [Nat.cast_mul,neg_mul,neg_neg,mul_comm A]
  refine ⟨ha,by rw [e]; ring,?_⟩
  have hq : 2 * (factors T m).coeff (d-2) + (second T m:ℤ) = (first T m:ℤ)^2 := by
    simpa only [first,second,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] using v
  calc
    _ = ((first T m:ℤ)*A)^2 - 2*A*(A*(factors T m).coeff (d-2)) := by
      rw [mul_pow,← hq]
      ring
    _ = _ := by rw [e,h2]; ring

theorem parallel_moments (ha : Prime F) (he : F.totalDegree = d) (hd : 2 ≤ d)
    (j k : Fin 2) (hjk : j ≠ k) (a : ℤ) :
    ∃ A B C D E G : ℤ, ∀ (b : ℤ) (p : ℕ → Fin 2 → ℤ),
      (∀ (t : ℕ) i, (Line.coords j a b i).eval (t:ℤ) = p t i) →
      ∀ (T : Finset ℕ) (m : ℕ → ℕ),
      (∀ t ∈ T, ∀ e : Exp2, e 0 + e 1 < m t → (shiftAt (p t) F).coeff e = 0) →
      (∑ t ∈ T, m t) = d →
      sectionData A B C D E G b T m ∧
      ∀ z : ℤ, (restrict j a b F).eval z = A*splitValue T m z := by
  obtain ⟨A,B,C,D,E,G,h⟩ := parallel_coefficients j k hjk a F d he.le hd
  refine ⟨A,-B,-C,B^2-2*A*D,2*B*C-2*A*E,C^2-2*A*G,?_⟩
  intro b p hp T m hm hs
  obtain ⟨hn,hf⟩ := saturated ha he hd j k hjk a b p hp T m hm hs
  obtain ⟨ht,h1,h2⟩ := h b
  rw [ht] at hn hf
  rw [hf,Polynomial.coeff_C_mul] at h1 h2
  refine ⟨equations hd hs hn h1 h2,fun z => ?_⟩
  rw [hf,Polynomial.eval_mul,Polynomial.eval_C,factors,Polynomial.eval_prod]
  simp only [splitValue,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,
    Polynomial.eval_C]

theorem vertical_moments (ha : Prime F) (he : F.totalDegree = d) (hd : 2 ≤ d) :
    ∃ A B C D E G : ℤ, ∀ (x : ℤ) (T : Finset ℕ) (m : ℕ → ℕ),
      (∀ t ∈ T, ∀ e : Exp2, e 0 + e 1 < m t →
        (shiftAt ![x,(t:ℤ)] F).coeff e = 0) →
      (∑ t ∈ T, m t) = d →
      sectionData A B C D E G x T m ∧ ∀ y : ℤ, eval ![x,y] F = A*splitValue T m y := by
  obtain ⟨A,B,C,D,E,G,h⟩ := parallel_moments ha he hd 0 1 (by decide) 0
  refine ⟨A,B,C,D,E,G,?_⟩
  intro x T m hm hs
  obtain ⟨hs',heval⟩ := h x _ (vertical_coords x) T m hm hs
  exact ⟨hs',fun y => (vertical_eval x y F).symm.trans (heval y)⟩

private theorem graph_eval (a b x : ℤ) (P : Biv) :
    (restrict 1 a b P).eval x = eval ![x,a*x+b] P := by
  have maps : (Polynomial.evalRingHom x).comp (restrict 1 a b) = eval ![x,a*x+b] := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [Line.restrict]
    · intro i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
        simp [Line.restrict,Line.coords]
  exact DFunLike.congr_fun maps P

theorem graph_moments (ha : Prime F) (he : F.totalDegree = d) (hd : 2 ≤ d) (a : ℤ) :
    ∃ A B C D E G : ℤ, ∀ (b : ℤ) (T : Finset ℕ) (m : ℕ → ℕ),
      (∀ t ∈ T, ∀ e : Exp2, e 0 + e 1 < m t →
        (shiftAt ![(t:ℤ),a*(t:ℤ)+b] F).coeff e = 0) →
      (∑ t ∈ T, m t) = d →
      sectionData A B C D E G b T m ∧ ∀ x : ℤ, eval ![x,a*x+b] F = A*splitValue T m x := by
  obtain ⟨A,B,C,D,E,G,h⟩ := parallel_moments ha he hd 1 0 (by decide) a
  refine ⟨A,B,C,D,E,G,?_⟩
  intro b T m hm hs
  obtain ⟨hs',heval⟩ := h b _ (graph_coords a b) T m hm hs
  exact ⟨hs',fun x => (graph_eval a b x F).symm.trans (heval x)⟩

end Erdos699.Peaks.Eight.Quint.Wide
