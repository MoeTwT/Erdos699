module

public import Erdos699.EightTrioSelect
public import Erdos699.EightFocusSlopes

/-! # A large denominator or at least four distinct reduced slopes

One strong mark in the three-direction system retains a large product
after removal of any three prescribed slopes of bounded height.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Trio
open Finset Slots Residual Solo
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1000000000

def others (n j t s : ℕ) (v w z : Dir) :=
  (cellSet n j t s).filter fun p =>
    Focus.slope n j p ≠ v ∧ Focus.slope n j p ≠ w ∧ Focus.slope n j p ≠ z

variable {n j t s : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))

include hij hj hbad

theorem outside_product (hh : heavy n j t s) {v w z : Dir}
    (hv : Focus.wide v) (hw : Focus.wide w) (hz : Focus.wide z) :
    n^117613 < (∏ p ∈ others n j t s v w z, top n 8 p)^24000000 := by
  apply (hh v w z hv hw hz).trans_le
  apply Nat.pow_le_pow_left
  apply Nat.le_of_dvd
  · exact prod_pos fun p h => pow_pos (cell_prime (mem_filter.mp h).1).1.pos _
  rw [others,prod_filter]
  apply prod_dvd_prod_of_dvd
  intro p hc
  by_cases h : Focus.slope n j p ≠ v ∧ Focus.slope n j p ≠ w ∧ Focus.slope n j p ≠ z
  · rw [ite_eq_left h]
    exact pow_dvd_pow p (Nat.sub_le _ _)
  obtain ⟨_,_,hco,hd⟩ := Focus.high_spec hij hj hbad hc
  have ha : hit (triple v w z) n j p t s (depth n 8 p) (depth n 8 p) := by
    right
    by_cases he : Focus.slope n j p = v
    · subst v
      exact ⟨0,by decide,hco,hd⟩
    by_cases he' : Focus.slope n j p = w
    · subst w
      exact ⟨1,by decide,hco,hd⟩
    have he'' : Focus.slope n j p = z := Classical.byContradiction (fun hf => h ⟨he,he',hf⟩)
    subst z
    exact ⟨2,by decide,hco,hd⟩
  rw [takeAt,Nat.findGreatest_eq ha,Nat.sub_self,pow_zero]
  exact one_dvd _

theorem alternative (hh : heavy n j t s) :
    (∃ v ∈ Focus.slopes n j t s, 2^40 < v.1) ∨ 3 < (Focus.slopes n j t s).card := by
  have hn : 0 < n := by omega
  by_cases hl : ∃ v ∈ Focus.slopes n j t s, 2^40 < v.1
  · exact Or.inl hl
  right
  have hw (v : Dir) (hv : v ∈ Focus.slopes n j t s) : Focus.wide v := by
    have hb : v.1 ≤ 2^40 := le_of_not_gt fun h => hl ⟨v,hv,h⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    obtain ⟨ha,hu,_⟩ := Focus.high_spec hij hj hbad hp
    exact ⟨ha,hb,hu.trans hb⟩
  have h3 := (Focus.alternative hij hj hbad (pair_bound hn hh)).resolve_left hl
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp h3
  have hne : (others n j t s a b c).Nonempty := by
    by_contra hf
    have h := outside_product hij hj hbad hh (hw a ha) (hw b hb) (hw c hc)
    rw [not_nonempty_iff_eq_empty.mp hf,prod_empty,one_pow] at h
    exact h.not_ge (Nat.one_le_pow _ _ hn)
  obtain ⟨p,hp⟩ := hne
  obtain ⟨hmem,hpa,hpb,hpc⟩ := mem_filter.mp hp
  exact three_lt_card_iff.mpr ⟨Focus.slope n j p,a,b,c,mem_image.mpr ⟨p,hmem,rfl⟩,
    ha,hb,hc,hpa,hpb,hpc,hab,hac,hbc⟩

theorem strong_alternative (hr : residues n 3 = ⟨5,1,0,2⟩) :
    ∃ t s : ℕ, t < 8 ∧ s ≤ t ∧ 0 < cost t s ∧ s ∈ strongMarks n j t ∧ heavy n j t s ∧
      ((∃ v ∈ Focus.slopes n j t s, 2^40 < v.1) ∨ 3 < (Focus.slopes n j t s).card) := by
  obtain ⟨t,s,ht,hs,hc,hm,hh⟩ := triple_strong hij hj hbad hr
  exact ⟨t,s,ht,hs,hc,hm,hh,alternative hij hj hbad hh⟩

omit hbad in
theorem slopes_exclusion (hr : residues n 3 = ⟨5,1,0,2⟩)
    (hc : ∀ t s : ℕ, t < 8 → s ≤ t → 0 < cost t s → s ∈ strongMarks n j t →
      (Focus.slopes n j t s).card ≤ 3 ∧ ∀ v ∈ Focus.slopes n j t s, v.1 ≤ 2^40) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_contra hf
  obtain ⟨t,s,ht,hs,hc',hm,_,h⟩ := strong_alternative hij hj hf hr
  obtain ⟨hcard,hden⟩ := hc t s ht hs hc' hm
  rcases h with ⟨v,hv,hv'⟩|hn
  · exact hv'.not_ge (hden v hv)
  exact hn.not_ge hcard

end Erdos699.Peaks.Eight.Quint.Pencil.Trio
