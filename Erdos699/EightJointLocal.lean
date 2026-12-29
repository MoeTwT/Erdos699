module

public import Erdos699.EightJointFive
import all Erdos699.LayerPotential
import all Erdos699.EightCyclicClasses

/-!
# Local counts with a common exceptional row for five placements

Each block has at most one exceptional row per placement. For a longer
initial interval the same proof uses the length of a weighted chain.
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Finset Erdos699.Peaks.Eight Erdos699.Peaks.Nine JointForm SplitSieve

set_option Elab.async false
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 1000000000

variable {s : Finset ℕ}

theorem JointUnique.block (hu : JointUnique) {a k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 1500000)
    (hbox : ∀ n ∈ s, a ≤ n ∧ n < a + 210^k)
    (h : ∀ n ∈ s, ∃ j, Fails n j) :
    s.card ≤ 64 ∧ (∑ n ∈ s, cap (residues n 3)) ≤ 1448 := by
  apply hu.budget (K:=1) h
  intro u
  apply card_le_one.mpr
  have eq (n : ℕ) (hn : n ∈ s.filter fun n => residues n 3 = u) : residues n k = u := by
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    obtain ⟨j,hj⟩ := h n hn
    exact (cover68.at_level hj.1 hj.2.1 hj.2.2 hk hk').2.trans
      ((cover68.at_level hj.1 hj.2.1 hj.2.2 le_rfl (by decide)).2.symm.trans he)
  have unique (n m : ℕ) (hn : n ∈ s) (hm : m ∈ s) (he : residues n k = residues m k) :
      m ≤ n := by
    by_contra! hlt
    have hd := (Nat.modEq_iff_dvd' hlt.le).mp (congruent_of_residues he)
    have hbig := Nat.le_of_dvd (by omega : 0 < m-n) hd
    have := (hbox n hn).1
    have := (hbox m hm).2
    omega
  intro n hn m hm
  have he := (eq n hn).trans (eq m hm).symm
  exact le_antisymm (unique m n (mem_filter.mp hm).1 (mem_filter.mp hn).1 he.symm)
    (unique n m (mem_filter.mp hn).1 (mem_filter.mp hm).1 he)

theorem JointUnique.scaled (hu : JointUnique) (t : ℕ)
    (hbox : ∀ n ∈ s, n < 2^(100000000*2^t))
    (h : ∀ n ∈ s, ∃ j, Fails n j) :
    s.card ≤ 63*((137*t+107)/100)+1 ∧
      (∑ n ∈ s, cap (residues n 3)) ≤ 1436*((137*t+107)/100)+12 := by
  apply hu.budget h
  intro u
  refine le_trans (Layers.Potential.count_classes t ((137*t+107)/100) [u]
    (Layers.Potential.steps _ _ (by omega)) ?_ ?_) (by simp)
  · exact fun n hn => List.mem_singleton.mpr (mem_filter.mp hn).2
  · exact fun n hn => ⟨hbox n (mem_filter.mp hn).1,h n (mem_filter.mp hn).1⟩

theorem JointUnique.five_triples (hu : JointUnique) {T : Finset (ℕ × ℕ × ℕ)}
    (hT : ∀ u ∈ T, exceptional u) (hp : ∀ u ∈ T, InFive (u.1 % 9261000)) : T.card ≤ 12 := by
  have ha (n : ℕ) (hn : n ∈ T.image Prod.fst) : InFive (n % 9261000) := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
    exact hp _ hu
  have hs := hu.rows (into_rows hT) ha
  refine (fiber_sum hT (fun _ => 12) ?_).trans ?_
  · exact fun n hn _ hS => (by_placement hS).trans (five_cap (ha n hn))
  rw [sum_const, smul_eq_mul]
  omega

end Erdos699.CyclicEight
