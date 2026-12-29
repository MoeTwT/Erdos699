module

public import Erdos699.EightJointHalf
public import Erdos699.EightSplitCaps
public import Erdos699.EightThreeClasses
public import Mathlib.Data.Set.Card

/-!
# Counting triples rather than just rows

Every exceptional triple with first index at least seven has first index
eight. On a fixed row its second index therefore determines the triple.
Combine this injection with the reduction to one row for three placements.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm
open Finset Nine SplitSieve Erdos699.CyclicEight

set_option Elab.async false
set_option maxHeartbeats 1800000

def exceptional (u : ℕ × ℕ × ℕ) : Prop :=
  let (n,i,j) := u
  7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
    ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

variable {n : ℕ} {S : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)}

theorem indices {u : ℕ × ℕ × ℕ} (hu : exceptional u) :
    u.2.1 = 8 ∧ Fails u.1 u.2.2 := by
  rcases u with ⟨n,i,j⟩
  obtain ⟨hi,hij,hj,h⟩ := hu
  obtain rfl := failure_ge_seven hi hij hj h
  exact ⟨rfl,hij,hj,h⟩

theorem by_placement (hS : ∀ x ∈ S, Fails n x) : S.card ≤ cap (residues n 3) := by
  rcases S.eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he]
  have h := hS x hx
  exact half hS fun _ hu => column_cap h.1 h.2.1 h.2.2 hu

theorem into_rows (hT : ∀ u ∈ T, exceptional u) :
    ∀ n ∈ T.image Prod.fst, ∃ j, Fails n j := by
  intro n hn
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
  exact ⟨_,(indices (hT u hu)).2⟩

theorem fiber_sum (hT : ∀ u ∈ T, exceptional u) (f : ℕ → ℕ)
    (hf : ∀ n ∈ T.image Prod.fst, ∀ S : Finset ℕ, (∀ j ∈ S, Fails n j) → S.card ≤ f n) :
    T.card ≤ ∑ n ∈ T.image Prod.fst, f n := by
  classical
  have hm : (T : Set (ℕ × ℕ × ℕ)).MapsTo Prod.fst (T.image Prod.fst) :=
    fun _ hu => mem_image_of_mem _ hu
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_le_sum
  intro n hn
  let U := T.filter fun u => u.1 = n
  let g := fun u : ℕ × ℕ × ℕ => u.2.2
  have hs (u : ℕ × ℕ × ℕ) (hu : u ∈ U) :
      u.1 = n ∧ u.2.1 = 8 ∧ Fails n (g u) := by
    obtain ⟨ht,he⟩ := mem_filter.mp hu
    exact ⟨he,(indices (hT u ht)).1, he ▸ (indices (hT u ht)).2⟩
  have hi : Set.InjOn g ↑U := by
    intro u hu v hv he
    exact Prod.ext ((hs u hu).1.trans (hs v hv).1.symm)
      (Prod.ext ((hs u hu).2.1.trans (hs v hv).2.1.symm) he)
  change U.card ≤ f n
  rw [← card_image_of_injOn hi]
  apply hf n hn
  intro j hj
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
  exact (hs u hu).2.2

theorem joint_triple (hT : ∀ u ∈ T, exceptional u)
    (hp : ∀ u ∈ T, ShortSpan.Three.placement (residues u.1 3)) : T.card ≤ 12 := by
  have ha (n : ℕ) (hn : n ∈ T.image Prod.fst) : ShortSpan.Three.placement (residues n 3) := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
    exact hp _ hu
  have hs : (T.image Prod.fst).card ≤ 1 := by
    apply card_le_one.mpr
    intro n hn m hm
    obtain ⟨j,hj⟩ := into_rows hT n hn
    obtain ⟨k,hk⟩ := into_rows hT m hm
    exact ShortSpan.Three.unique hj.1 hj.2.1 hj.2.2 hk.1 hk.2.1 hk.2.2 (ha _ hn) (ha _ hm)
  refine (fiber_sum hT (fun _ => 12) ?_).trans ?_
  swap
  · rw [sum_const, smul_eq_mul]
    omega
  intro n hn S hS
  refine (by_placement hS).trans ?_
  rcases ha n hn with h|h|h
  · rw [h,cap_025.2.1]; decide
  · rw [h,cap_025.1]; decide
  · rw [h,cap_025.2.2]

theorem finite_bound {α : Type} (A : Set α) (K : ℕ)
    (hk : ∀ U : Finset α, (∀ x ∈ U, x ∈ A) → U.card ≤ K) :
    A.Finite ∧ A.ncard ≤ K := by
  have hf : A.Finite := by
    by_contra hi
    obtain ⟨U,hu,he⟩ := Set.Infinite.exists_subset_card_eq hi (K+1)
    have := hk U (fun _ hx => hu hx)
    omega
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact ⟨hf, hk _ fun _ hx => hf.mem_toFinset.mp hx⟩

end Erdos699.Peaks.Eight.JointForm
