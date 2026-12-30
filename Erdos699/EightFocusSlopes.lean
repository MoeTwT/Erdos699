module

public import Erdos699.EightFocusSelect
public import Erdos699.EightFocusReduce

/-! # A large reduced denominator or three distinct slopes

At one fixed active cell we may delete any two bounded reduced
directions, including every prime that shares either direction.
The full powers of the other primes must still have a large product.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Focus
open Finset Slots Residual Solo
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

def others (n j t s : ℕ) (v w : Dir) :=
  (cellSet n j t s).filter fun p => slope n j p ≠ v ∧ slope n j p ≠ w

def slopes (n j t s : ℕ) := (cellSet n j t s).image (slope n j)

variable {n j t s : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))

include hij hj hbad

theorem outside_product (hh : heavy n j t s) {v w : Dir} (hv : wide v) (hw : wide w) :
    n^76715 < (∏ p ∈ others n j t s v w, top n 8 p)^21000000 := by
  apply (hh v w hv hw).trans_le
  apply Nat.pow_le_pow_left
  apply Nat.le_of_dvd
  · exact prod_pos fun p h => pow_pos (cell_prime (mem_filter.mp h).1).1.pos _
  apply (mass_dvd_unhit n j t s (pair v w)).trans
  apply prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨hc,hf⟩ := mem_filter.mp hp
  obtain ⟨_,_,hco,hd⟩ := high_spec hij hj hbad hc
  refine mem_filter.mpr ⟨hc,?_,?_⟩
  · rintro rfl
    exact hf (Or.inr ⟨0,by decide,hco,hd⟩)
  rintro rfl
  exact hf (Or.inr ⟨1,by decide,hco,hd⟩)

theorem third (hh : heavy n j t s) {v w : Dir} (hv : wide v) (hw : wide w) :
    ∃ z ∈ slopes n j t s, z ≠ v ∧ z ≠ w := by
  have hn : 0 < n := by omega
  have he : (others n j t s v w).Nonempty := by
    by_contra hf
    have hl := outside_product hij hj hbad hh hv hw
    rw [not_nonempty_iff_eq_empty.mp hf,prod_empty,one_pow] at hl
    exact hl.not_ge (Nat.one_le_pow _ _ hn)
  obtain ⟨p,hp⟩ := he
  obtain ⟨hc,hne⟩ := mem_filter.mp hp
  exact ⟨slope n j p,mem_image.mpr ⟨p,hc,rfl⟩,hne⟩

theorem alternative (hh : heavy n j t s) :
    (∃ v ∈ slopes n j t s, 2^40 < v.1) ∨ 2 < (slopes n j t s).card := by
  by_cases hl : ∃ v ∈ slopes n j t s, 2^40 < v.1
  · exact Or.inl hl
  right
  have hw (v : Dir) (hv : v ∈ slopes n j t s) : wide v := by
    have hb : v.1 ≤ 2^40 := le_of_not_gt fun h => hl ⟨v,hv,h⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    obtain ⟨ha,hu,_⟩ := high_spec hij hj hbad hp
    exact ⟨ha,hb,hu.trans hb⟩
  have h0 : wide (1,0) := by unfold wide; decide
  obtain ⟨v,hv,_⟩ := third hij hj hbad hh h0 h0
  obtain ⟨w,hw',hwv,_⟩ := third hij hj hbad hh (hw v hv) (hw v hv)
  obtain ⟨u,hu,huv,huw⟩ := third hij hj hbad hh (hw v hv) (hw w hw')
  exact two_lt_card_iff.mpr ⟨u,w,v,hu,hw',hv,huw,huv,hwv⟩

theorem active_alternative (hr : residues n 3 = ⟨5,1,0,2⟩) :
    ∃ t s : ℕ, t < 8 ∧ s ≤ t ∧ 0 < LiftDigit.Joint76.need t s ∧
      s ∈ strongMarks n j t ∧ heavy n j t s ∧
      ((∃ v ∈ slopes n j t s, 2^40 < v.1) ∨ 2 < (slopes n j t s).card) := by
  obtain ⟨t,s,ht,hs,ha,hm,hh⟩ := active_strong hij hj hbad hr
  exact ⟨t,s,ht,hs,ha,hm,hh,alternative hij hj hbad hh⟩

omit hbad in
theorem slopes_exclusion (hr : residues n 3 = ⟨5,1,0,2⟩)
    (hc : ∀ t s : ℕ, t < 8 → s ≤ t → 0 < LiftDigit.Joint76.need t s →
      s ∈ strongMarks n j t → (slopes n j t s).card ≤ 2 ∧
        ∀ v ∈ slopes n j t s, v.1 ≤ 2^40) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_contra hf
  obtain ⟨t,s,ht,hs,ha,hm,_,h⟩ := active_alternative hij hj hf hr
  obtain ⟨hcard,hden⟩ := hc t s ht hs ha hm
  rcases h with ⟨v,hv,hv'⟩|hn
  · exact hv'.not_ge (hden v hv)
  exact hn.not_ge hcard

end Erdos699.Peaks.Eight.Quint.Pencil.Focus
