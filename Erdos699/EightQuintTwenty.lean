module

public import Erdos699.EightQuintBox
public import Erdos699.EightQuintEscape
public import Erdos699.EightQuintFactor
public import Erdos699.EightQuintFactorForce
public import Erdos699.EightQuintElimQuartic

/-!
# Excluding nineteen strong marks at a single candidate

The argument applies simultaneously to 5102, 2015 and 1025.
Two independent quintics through the strong marks would both have to
vanish at the candidate. The quartic obstruction excludes a factor of
degree at most four there, so elimination gives a contradiction.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open Finset MvPolynomial ShortSpan Solo

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

variable {n j : ℕ}

theorem independent_obstruction (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) {F G : Biv}
    (hf : F ≠ 0) (hg : G ≠ 0) (sf : Small F) (sg : Small G)
    (hi : ∃ d, F.coeff d ≠ 0 ∧ G.coeff d = 0)
    (hF : ∀ t : ℕ, t < 8 → ∀ s ∈ strongMarks n j t, eval ![(t:ℤ),(s:ℤ)] F = 0)
    (hG : ∀ t : ℕ, t < 8 → ∀ s ∈ strongMarks n j t, eval ![(t:ℤ),(s:ℤ)] G = 0) : False := by
  have h0 := forced_zero hij hj hbad sf hF
  have h1 := forced_zero hij hj hbad sg hG
  obtain ⟨A,ha,hd,he⟩ := factor_large hf sf h0 (no_four hij hj hbad hr)
  exact quintic_escape (large hij hj hbad) hf hg sf sg hi ha hd he h0 h1

theorem twenty_strong (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) : 20 ≤ strongCount n j := by
  by_contra! h
  let S := ((range 8).sigma (strongMarks n j)).image fun p => (p.1,p.2)
  have hc : S.card ≤ 19 := by
    apply card_image_le.trans
    rw [card_sigma]
    exact Nat.le_of_lt_succ h
  have hgrid (p : ℕ × ℕ) (hp : p ∈ S) : p.1 < 8 ∧ p.2 < 8 := by
    obtain ⟨⟨t,s⟩,hm,rfl⟩ := mem_image.mp hp
    obtain ⟨ht,hs⟩ := mem_sigma.mp hm
    have ht' := mem_range.mp ht
    exact ⟨ht',(Quartic025.mark_le hij hj hbad ht' (mem_filter.mp hs).1).trans_lt ht'⟩
  have hmem (t : ℕ) (ht : t < 8) (s : ℕ) (hs : s ∈ strongMarks n j t) : (t,s) ∈ S :=
    mem_image.mpr ⟨⟨t,s⟩,mem_sigma.mpr ⟨mem_range.mpr ht,hs⟩,rfl⟩
  obtain ⟨F,G,hf,hg,sf,sg,hi,hF,hG⟩ := two_quintics S hc hgrid
  exact independent_obstruction hij hj hbad hr hf hg sf sg hi
    (fun t ht s hs => hF (t,s) (hmem t ht s hs)) (fun t ht s hs => hG (t,s) (hmem t ht s hs))

end Erdos699.Peaks.Eight.Quint
