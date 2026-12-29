module

public import Erdos699.EightVariableNeighbors
public import Erdos699.EightVariableCuts23
public import Erdos699.EightVariableCuts24
public import Erdos699.EightVariableCuts25
public import Erdos699.EightVariableCuts26
public import Erdos699.EightVariableCuts27

/-! # Possible sums of local orders in degrees 23 through 27 -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025 Conic025 ExtendedContact
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 2000000000


variable {n j : ℕ} {F : Biv} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hf : Prime F)
    (hb : ∀ e, (F.coeff e).natAbs ≤ 2^4000) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
include hij hj hbad hr hf hb hz

theorem profile23 (hd : F.totalDegree = 23) :
    ∃ m, Vectors23 m ∧ Survives 23 m := by
  obtain ⟨μ,c,he,⟨h1,h2⟩,hs⟩ :=
    candidate hij hj hbad hr hf hd (by decide) (by decide) hb hz
  have hv := vectors23 he (cuts23 hij hj hbad hr c hd) h1 h2
  have hg : 3 ≤ (occupiedOrders μ).c := by
    rcases hv with e|e|e|e|e|e <;> rw [e] <;> decide
  refine ⟨_,?_,hs hg⟩
  exact hv

def Remaining24 (m : Quad) : Prop :=
  m = ⟨7,7,7,7⟩ ∨
  m = ⟨6,8,6,8⟩ ∨
  m = ⟨7,8,6,7⟩ ∨
  m = ⟨7,9,4,9⟩

theorem profile24 (hd : F.totalDegree = 24) :
    ∃ m, Remaining24 m ∧ Survives 24 m := by
  obtain ⟨μ,c,he,⟨h1,h2⟩,hs⟩ :=
    candidate hij hj hbad hr hf hd (by decide) (by decide) hb hz
  have hv := vectors24 he (cuts24 hij hj hbad hr c hd) h1 h2
  have hg : 3 ≤ (occupiedOrders μ).c := by
    rcases hv with e|e|e|e|e <;> rw [e] <;> decide
  refine ⟨_,?_,hs hg⟩
  rcases hv with e|e|e|e|e
  · exact (pair24 hij hj hbad hr c hd (by simp [e]) (by simp [e])).elim
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inr (Or.inr (e)))

def Remaining25 (m : Quad) : Prop :=
  m = ⟨6,8,6,8⟩ ∨
  m = ⟨6,8,6,9⟩ ∨
  m = ⟨7,8,6,8⟩ ∨
  m = ⟨8,8,6,8⟩ ∨
  m = ⟨7,8,7,7⟩ ∨
  m = ⟨7,9,5,8⟩ ∨
  m = ⟨8,9,5,8⟩

theorem profile25 (hd : F.totalDegree = 25) :
    ∃ m, Remaining25 m ∧ Survives 25 m := by
  obtain ⟨μ,c,he,⟨h1,h2⟩,hs⟩ :=
    candidate hij hj hbad hr hf hd (by decide) (by decide) hb hz
  have hv := vectors25 he (cuts25 hij hj hbad hr c hd) h1 h2
  have hg : 3 ≤ (occupiedOrders μ).c := by
    rcases hv with e|e|e|e|e|e|e|e <;> rw [e] <;> decide
  refine ⟨_,?_,hs hg⟩
  rcases hv with e|e|e|e|e|e|e|e
  · exact (pair25 hij hj hbad hr c hd (by simp [e]) (by simp [e])).elim
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (e))))))

def Remaining26 (m : Quad) : Prop :=
  m = ⟨6,8,7,9⟩ ∨
  m = ⟨7,8,7,8⟩ ∨
  m = ⟨7,9,6,8⟩ ∨
  m = ⟨8,9,6,8⟩ ∨
  m = ⟨9,7,8,7⟩ ∨
  m = ⟨9,5,11,5⟩

theorem profile26 (hd : F.totalDegree = 26) :
    ∃ m, Remaining26 m ∧ Survives 26 m := by
  obtain ⟨μ,c,he,⟨h1,h2⟩,hs⟩ :=
    candidate hij hj hbad hr hf hd (by decide) (by decide) hb hz
  have hv := vectors26 he (cuts26 hij hj hbad hr c hd) h1 h2
  have hg : 3 ≤ (occupiedOrders μ).c := by
    rcases hv with e|e|e|e|e|e|e|e|e|e <;> rw [e] <;> decide
  refine ⟨_,?_,hs hg⟩
  rcases hv with e|e|e|e|e|e|e|e|e|e
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact (pair26 hij hj hbad hr c hd (by simp [e]) (by simp [e])).elim
  · exact (pair26 hij hj hbad hr c hd (by simp [e]) (by simp [e])).elim
  · exact (pair26 hij hj hbad hr c hd (by simp [e]) (by simp [e])).elim
  · exact (pair26 hij hj hbad hr c hd (by simp [e]) (by simp [e])).elim
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (e)))))

def Remaining27 (m : Quad) : Prop :=
  m = ⟨7,8,8,8⟩ ∨
  m = ⟨7,9,7,8⟩ ∨
  m = ⟨8,8,8,7⟩ ∨
  m = ⟨9,8,8,7⟩ ∨
  m = ⟨7,9,6,9⟩ ∨
  m = ⟨7,9,6,10⟩ ∨
  m = ⟨8,9,6,9⟩ ∨
  m = ⟨8,10,5,9⟩ ∨
  m = ⟨9,10,5,9⟩ ∨
  m = ⟨9,6,11,5⟩

theorem profile27 (hd : F.totalDegree = 27) :
    ∃ m, Remaining27 m ∧ Survives 27 m := by
  obtain ⟨μ,c,he,⟨h1,h2⟩,hs⟩ :=
    candidate hij hj hbad hr hf hd (by decide) (by decide) hb hz
  have hv := vectors27 he (cuts27 hij hj hbad hr c hd) h1 h2
  have hg : 3 ≤ (occupiedOrders μ).c := by
    rcases hv with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> rw [e] <;> decide
  refine ⟨_,?_,hs hg⟩
  rcases hv with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · exact (pair27 hij hj hbad hr c hd (by simp [e]) (by simp [e])).elim
  · exact (pair27 hij hj hbad hr c hd (by simp [e]) (by simp [e])).elim
  · exact (pair27 hij hj hbad hr c hd (by simp [e]) (by simp [e])).elim
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact (pair27 hij hj hbad hr c hd (by simp [e]) (by simp [e])).elim
  · exact (pair27 hij hj hbad hr c hd (by simp [e]) (by simp [e])).elim
  · exact (pair27 hij hj hbad hr c hd (by simp [e]) (by simp [e])).elim
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (e)))))))))

end Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
