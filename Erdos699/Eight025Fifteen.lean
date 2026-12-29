module

public import Erdos699.Eight025ConicForce
public import Erdos699.Eight025ConicSplit
public import Erdos699.EightConicCount
import all Erdos699.EightPairMass

/-!
# At least fifteen distinct large prime divisors in the three 025 cases

Among the four unoccupied rows at most one can have two supporting
labels, even allowing a multiplier bounded by 2^950 on each row.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Conic025
open Finset ShortSpan

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000

private theorem impossible_order {n j t u v w : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ho : ordering t u v w)
    (htp : Paid n j t) (hup : Paid n j u) : False := by
  have hc : t < 8 ∧ u < 8 ∧ v < 8 ∧ w < 8 ∧ t ≠ u ∧ t ≠ v ∧ u ≠ v ∧
      v ∈ ({3,4,6,7} : Finset ℕ) ∧ w ∈ ({3,4,6,7} : Finset ℕ) := by
    unfold ordering at ho
    simp only [mem_insert,mem_singleton]
    omega
  obtain ⟨ht,hu,hv,hw,htu,htv,huv,hvm,hwm⟩ := hc
  obtain ⟨a,b,hab,hb,hpa⟩ := htp
  obtain ⟨c,d,hcd,hd,hpc⟩ := hup
  obtain ⟨e,he,_,hge⟩ := thick_other hij hj hbad hv (free hr hvm) (Nat.zero_le _)
  obtain ⟨i,hi,hie,hgi⟩ := thick_other hij hj hbad hv (free hr hvm) he
  obtain ⟨f,hf,_,hgf⟩ := thick_other hij hj hbad hw (free hr hwm) (Nat.zero_le _)
  obtain ⟨g,hg,hgf',hgg⟩ := thick_other hij hj hbad hw (free hr hwm) hf
  have hn := force hij hj ht hu hv htu htv huv hab hb hcd hd he hpa hpc hge
  have root (r s : ℕ) (hr : r < 8) (hs : s ≤ r) (hgs : 2^48 < Nat.gcd (n-r) (j-s)) :
      F t u v a b c d e r s = 0 := by
    apply root_of_large hn (grid_dvd (by omega : r ≤ n) (by omega : s ≤ j))
    exact (value_bound (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) le_rfl (by omega) (by omega)).trans_lt
        (lt_trans (by decide : 2^18*7^2 < 2^48) hgs)
  have small : (2:ℕ)^48 ≤ 2^2000 := by decide
  have h00 : F t u v a b c d e 0 0 = 0 :=
    root 0 0 (by decide) (by decide) (gcd_large hij hj hbad hr)
  have hff := root w f hw hf (small.trans_lt hgf)
  have hgg' := root w g hw hg (small.trans_lt hgg)
  refine no_split ho hab hb hcd hd he hn h00
    ⟨i,hi,hie,root v i hv hi (small.trans_lt hgi)⟩ ?_ hij hj ?_
  · rcases lt_or_gt_of_ne hgf' with h|h
    · exact ⟨g,f,h,hf,hgg',hff⟩
    exact ⟨f,g,h,hg,hff,hgg'⟩
  intro x hx y _
  simp only [mem_insert,mem_singleton] at hx
  exact PairMass.separated hij hj hbad ht (by omega) hu htu

private theorem select_order {t u : ℕ} (ht : t ∈ ({3,4,6,7} : Finset ℕ))
    (hu : u ∈ ({3,4,6,7} : Finset ℕ)) (htu : t < u) : ∃ v w, ordering t u v w := by
  simp only [mem_insert,mem_singleton] at ht hu
  rcases ht with rfl|rfl|rfl|rfl <;> rcases hu with rfl|rfl|rfl|rfl <;> try omega
  · exact ⟨6,7,by unfold ordering; omega⟩
  · exact ⟨4,7,by unfold ordering; omega⟩
  · exact ⟨4,6,by unfold ordering; omega⟩
  · exact ⟨3,7,by unfold ordering; omega⟩
  · exact ⟨3,6,by unfold ordering; omega⟩
  exact ⟨3,4,by unfold ordering; omega⟩

theorem not_both_paid {n j t u : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (ht : t ∈ ({3,4,6,7} : Finset ℕ)) (hu : u ∈ ({3,4,6,7} : Finset ℕ)) (hne : t ≠ u)
    (htp : Paid n j t) (hup : Paid n j u) : False := by
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨v,w,ho⟩ := select_order ht hu h
    exact impossible_order hij hj hbad hr ho htp hup
  obtain ⟨v,w,ho⟩ := select_order hu ht h
  exact impossible_order hij hj hbad hr ho hup htp

theorem fifteen_large {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    15 ≤ ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card := by
  apply fifteen hij hj hbad hr
  intro t ht u hu hne
  by_contra! h
  exact not_both_paid hij hj hbad hr ht hu hne
    (paid_of_two hij hj hbad hr ht (Nat.le_of_lt_succ h.1))
    (paid_of_two hij hj hbad hr hu (Nat.le_of_lt_succ h.2))

end Erdos699.Peaks.Eight.Conic025
