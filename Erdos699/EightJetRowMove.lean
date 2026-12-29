module

public import Erdos699.JetLine
public import Erdos699.JetGrid

/-!
# Changing one lower bound shared by an entire row

Adding the equation X + Y = t as a factor costs exactly one degree.
Conversely it can be removed if the prescribed mass on row t exceeds
the degree. These operations apply to arbitrary nonzero polynomials.
-/

@[expose] public section
namespace Erdos699.JetCover.Grid.RowMove
open Finset MvPolynomial

set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

variable {K : Type} [Field K] [CharZero K] {r : Fin 8 → ℕ} {F : Plane K}

def updateRow (r : Fin 8 → ℕ) (t : Fin 8) (n : ℕ) (z : Fin 8) :=
  if z = t then n else r z

private theorem on_row (K : Type) [Field K] [CharZero K] (t : Fin 8) (i : Fin 36) :
    row i = t ↔ points K i 0 = -1 * points K i 1 + t.val := by
  rw [neg_one_mul,neg_add_eq_sub,eq_sub_iff_add_eq]
  change row i = t ↔ (x i : K) + y i = t.val
  rw [← Nat.cast_add, ← row_eq, Nat.cast_inj, Fin.ext_iff]

theorem raise (t : Fin 8) (hf : F ≠ 0)
    (hm : ∀ i, F ∈ pointIdeal (points K i) ^ r (row i)) :
    ∃ G : Plane K, G ≠ 0 ∧ G.totalDegree = F.totalDegree + 1 ∧
      ∀ i, G ∈ pointIdeal (points K i) ^ updateRow r t (r t+1) (row i) := by
  let L := graphLine 0 1 (-1 : K) t.val
  have hl : L ≠ 0 := graphLine_ne_zero _ _ (by decide) _ _
  refine ⟨F*L,mul_ne_zero hf hl,?_,?_⟩
  · rw [totalDegree_mul_of_isDomain hf hl,show L.totalDegree = 1 from graphLine_degree _ _ (by decide) _ _]
  intro i
  by_cases hi : row i = t
  · have hL : L ∈ pointIdeal (points K i) := by
      simp [L,pointIdeal,RingHom.mem_ker,graphLine,(on_row K t i).mp hi]
    have hF := hm i
    rw [hi] at hF
    rw [updateRow,ite_eq_left hi,pow_succ]
    exact Ideal.mul_mem_mul hF hL
  · rw [updateRow,ite_eq_right hi]
    exact Ideal.mul_mem_right _ _ (hm i)

private theorem sizes : ∀ t : Fin 8, (univ.filter (fun i => row i = t)).card = t.val+1 := by
  decide +kernel

theorem lower (t : Fin 8) (hf : F ≠ 0)
    (hm : ∀ i, F ∈ pointIdeal (points K i) ^ r (row i))
    (h : F.totalDegree < (t.val+1)*r t) :
    ∃ G : Plane K, G ≠ 0 ∧ F.totalDegree = G.totalDegree + 1 ∧
      ∀ i, G ∈ pointIdeal (points K i) ^ updateRow r t (r t-1) (row i) := by
  let s := univ.filter (fun i => row i = t)
  have he : (∑ i ∈ s, r (row i)) = (t.val+1)*r t := by
    calc
      _ = ∑ _i ∈ s, r t := sum_congr rfl fun _ hi => congrArg r (mem_filter.mp hi).2
      _ = _ := by rw [sum_const,smul_eq_mul,show s.card = t.val+1 from sizes t]
  have hi (i) : i ∈ s ↔ points K i 0 = -1 * points K i 1 + t.val := by
    simp only [s,mem_filter,mem_univ,true_and,on_row K t i]
  obtain ⟨G,_,hg,hdeg,hjet⟩ := remove_line 0 1 (by decide) (-1 : K) t.val s
    (points K) (fun i => r (row i)) (points_injective K).injOn hi F hf hm (he.symm ▸ h)
  refine ⟨G,hg,hdeg,fun i => ?_⟩
  have hj := hjet i
  by_cases ht : row i = t <;> simpa [updateRow,ht,s,pointIdeal] using hj

end Erdos699.JetCover.Grid.RowMove
