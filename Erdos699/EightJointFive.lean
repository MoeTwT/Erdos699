module

public import Erdos699.EightJointCount
public import Erdos699.EightThreeCount
public import Erdos699.LayerPotential
import all Erdos699.EightThreeCount
import all Erdos699.LayerPotential
import all Erdos699.EightOrdTwo
import all Erdos699.EightCyclicClasses

/-!
# Counting when five placements share one exceptional row

One choice of representative works at all precisions. The estimate
on triples uses the sum of the column caps on the other 63 classes.
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Finset Erdos699.Peaks.Eight Erdos699.Peaks.Nine JointForm SplitSieve

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 1000000000

abbrev InFive (r : ℕ) : Prop := InPair r ∨ InTriple r

def classes64 (a : ℕ) := a :: remaining63

theorem tables64_check {a : ℕ} (ha : InFive a) :
    (classes64 a).length = 64 ∧ (classes64 a).Nodup ∧ a ∈ classes64 a := by
  have hna : a ∉ remaining63 := by
    intro hm
    have hh : ¬InPair a ∧ ¬InTriple a := of_decide_eq_true (List.mem_filter.mp hm).2
    exact ha.elim hh.1 hh.2
  have nd : remaining63.Nodup := rowClasses68_check.2.1.filter _
  simp [classes64, remaining63_length, hna, nd]

theorem remaining_cost : ∑ u ∈ (positionsOf remaining63).toFinset, cap u = 1436 := by
  decide +kernel

theorem five_cap {n : ℕ} (hr : InFive (n % 9261000)) : cap (residues n 3) ≤ 12 := by
  rcases hr with h|h
  · rcases in_pair h with hx|hx <;> rw [hx] <;> decide +kernel
  · rcases triple_placement h with hx|hx|hx <;> rw [hx] <;> decide +kernel

def JointUnique : Prop :=
  ∀ {n m j k : ℕ}, Fails n j → Fails m k →
    InFive (n % 9261000) → InFive (m % 9261000) → n = m

theorem JointUnique.cover (hu : JointUnique) : ∃ a, InFive a ∧ RowCover (classes64 a) := by
  obtain ⟨a,ha,pa⟩ := choose_class InFive (x:=143376) (Or.inl (Or.inl rfl)) (by
    rintro n m ⟨j,h⟩ ⟨k,g⟩
    exact hu (j:=j) (k:=k) h g)
  refine ⟨a,ha,?_⟩
  intro n j k hij hj hbad hk hk'
  obtain ⟨hm,he⟩ := cover68.at_level hij hj hbad hk hk'
  have mem : n % 9261000 ∈ classes64 a := by
    apply List.mem_cons.mpr
    by_cases h : InFive (n % 9261000)
    · exact Or.inl (pa n ⟨j,hij,hj,hbad⟩ h)
    exact Or.inr (List.mem_filter.mpr ⟨hm,decide_eq_true (not_or.mp h)⟩)
  exact ⟨mem,List.mem_map.mpr ⟨_,mem,he.symm⟩⟩

variable {s : Finset ℕ}

theorem JointUnique.rows (hu : JointUnique)
    (h : ∀ n ∈ s, ∃ j, Fails n j) (hr : ∀ n ∈ s, InFive (n%9261000)) :
    s.card ≤ 1 := by
  apply card_le_one.mpr
  intro n hn m hm
  obtain ⟨_,hj⟩ := h n hn
  obtain ⟨_,hk⟩ := h m hm
  exact hu hj hk (hr _ hn) (hr _ hm)

private theorem inside {n : ℕ} (h : outsideFive (n % 9261000) ≠ true) :
    InFive (n % 9261000) := by
  by_contra hn
  exact h (decide_eq_true (not_or.mp hn))

theorem JointUnique.budget (hu : JointUnique) {K : ℕ} (h : ∀ n ∈ s, ∃ j, Fails n j)
    (hb : ∀ u : Quad, (s.filter fun n => residues n 3 = u).card ≤ K) :
    s.card ≤ 63*K+1 ∧ (∑ n ∈ s, cap (residues n 3)) ≤ 1436*K+12 := by
  let P := fun n : ℕ => outsideFive (n%9261000) = true
  let f := fun n => residues n 3
  let U := (positionsOf remaining63).toFinset
  let V := s.filter P
  let W := s.filter fun n => ¬P n
  have hv : V ⊆ s := filter_subset _ _
  have hw : W ⊆ s := filter_subset _ _
  have hr (n : ℕ) (hn : n ∈ W) := inside (n:=n) (mem_filter.mp hn).2
  have hW := hu.rows (s:=W) (fun n hn => h n (hw hn)) hr
  have hV : (V : Set ℕ).MapsTo f U := by
    intro n hn
    obtain ⟨j,hj⟩ := h n (hv hn)
    exact List.mem_toFinset.mpr
      (cover68.filtered outsideFive hj.1 hj.2.1 hj.2.2 le_rfl (by decide) (mem_filter.mp hn).2).2
  have bs (u : Quad) : (V.filter fun n => f n = u).card ≤ K :=
    (card_le_card (filter_subset_filter _ hv)).trans (hb u)
  constructor
  · rw [← card_filter_add_card_filter_not (s:=s) P]
    refine Nat.add_le_add ?_ hW
    change V.card ≤ _
    rw [card_eq_sum_card_fiberwise hV]
    refine (sum_le_sum (fun u _ => bs u)).trans ?_
    rw [sum_const, smul_eq_mul]
    apply Nat.mul_le_mul_right
    exact (positionsOf remaining63).toFinset_card_le.trans_eq (by
      rw [positionsOf,List.length_map,remaining63_length])
  rw [← sum_filter_add_sum_filter_not s P]
  apply Nat.add_le_add
  · change (∑ n ∈ V, cap (f n)) ≤ _
    rw [← sum_fiberwise_of_maps_to' hV cap, ← remaining_cost, Finset.sum_mul]
    apply sum_le_sum
    intro u _
    rw [sum_const, smul_eq_mul, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (bs u)
  · refine (sum_le_sum (s:=W) (fun n hn => five_cap (hr n hn))).trans ?_
    rw [sum_const, smul_eq_mul]
    omega

end Erdos699.CyclicEight
