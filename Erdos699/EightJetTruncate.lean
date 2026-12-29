module

public import Erdos699.EightJetUnbounded

/-!
# A four-row truncation inequality at every integer scale

The four occupied orders can be smaller than their thresholds. Multiply
by the corresponding row equations to pay for each deficit. Applying this
to a power of the curve gives an inequality with no restrictions on any
of the eight orders or on the scaling parameter.
-/

@[expose] public section
namespace Erdos699.JetCover.Grid.Seven
open RowMove MvPolynomial

set_option Elab.async false
set_option maxHeartbeats 240000

variable {K : Type} [Field K] [CharZero K] {r : Fin 8 → ℕ} {F : Plane K}

private theorem fill (t : Fin 8) (v : ℕ) (hf : F ≠ 0)
    (hm : ∀ i, F ∈ pointIdeal (points K i) ^ r (row i)) :
    ∃ G : Plane K, G ≠ 0 ∧ G.totalDegree ≤ F.totalDegree + (v-r t) ∧
      ∀ i, G ∈ pointIdeal (points K i) ^ updateRow r t v (row i) := by
  generalize he : v-r t = k
  induction k generalizing v with
  | zero =>
    refine ⟨F,hf,le_rfl,?_⟩
    intro i
    apply Ideal.pow_le_pow_right _ (hm i)
    unfold updateRow
    by_cases hi : row i = t
    · rw [ite_eq_left hi,hi]
      omega
    · rw [ite_eq_right hi]
  | succ k ih =>
    obtain ⟨G,hg,hd,hjet⟩ := ih (v-1) (by omega)
    obtain ⟨H,hh,hdeg,hhjet⟩ := raise (F:=G) (r:=updateRow r t (v-1)) t hg hjet
    have hup : updateRow (updateRow r t (v-1)) t (updateRow r t (v-1) t+1) = updateRow r t v := by
      funext j
      by_cases hj : j = t
      · subst j
        simp only [updateRow,ite_true]
        omega
      · simp only [updateRow,ite_eq_right hj]
    rw [hup] at hhjet
    exact ⟨H,hh,by omega,hhjet⟩

theorem deficit (hf : F ≠ 0) (hm : ∀ i, F ∈ pointIdeal (points K i) ^ r (row i)) :
    load r + 52 ≤ F.totalDegree + (65-r 0) + (51-r 1) + (41-r 2) + (22-r 5) := by
  obtain ⟨_,h0,e0,j0⟩ := fill 0 65 hf hm
  obtain ⟨_,h1,e1,j1⟩ := fill 1 51 h0 j0
  obtain ⟨_,h2,e2,j2⟩ := fill 2 41 h1 j1
  obtain ⟨G,h5,e5,j5⟩ := fill 5 22 h2 j2
  let r5 := updateRow (updateRow (updateRow (updateRow r 0 65) 1 51) 2 41) 5 22
  have ho : ∀ i ∉ free, r5 i = core i := by
    intro i hi
    have cc : ∀ t : Fin 8, t ∉ free → (t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 5) := by decide +kernel
    rcases cc i hi with rfl|rfl|rfl|rfl <;> rfl
  have hl : load r5 = load r := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [free,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> rfl
  have hbound := free_degree (r:=r5) (F:=G) ho h5 j5
  rw [hl] at hbound
  simp [updateRow] at e1 e2 e5
  omega

/-- A single uniform inequality for all eight row minima, at every scale. -/
theorem truncated (k : ℕ) (hf : F ≠ 0) (hm : ∀ i, F ∈ pointIdeal (points K i) ^ r (row i)) :
    k*load r + min (k*r 0) 65 + min (k*r 1) 51 + min (k*r 2) 41 + min (k*r 5) 22 ≤
      k*F.totalDegree + 127 := by
  have hp (i : Fin 36) : F^k ∈ pointIdeal (points K i) ^ (k*r (row i)) := by
    rw [Nat.mul_comm, pow_mul]
    exact Ideal.pow_mem_pow (hm i) k
  have h := deficit (r:=fun t => k*r t) (pow_ne_zero k hf) hp
  have hl : load (fun t => k*r t) = k*load r := (Finset.mul_sum ..).symm
  rw [hl] at h
  have hd := totalDegree_pow F k
  have eq (x y : ℕ) : min x y + (y-x) = y := by omega
  have h0 := eq (k*r 0) 65
  have h1 := eq (k*r 1) 51
  have h2 := eq (k*r 2) 41
  have h5 := eq (k*r 5) 22
  omega

end Erdos699.JetCover.Grid.Seven
