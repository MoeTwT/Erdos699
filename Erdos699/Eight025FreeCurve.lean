module

public import Erdos699.Eight025SeventeenCurve
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# A quartic from thirteen marks on the four unoccupied rows

No cardinality is imposed on the occupied rows. The origin and the
thirteen unoccupied marks suffice for interpolation, and divisibility
then propagates the equation to every triangular point whose gcd is
larger than the local height bound.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open ShortSpan Finset Cubic025

set_option Elab.async false
set_option maxHeartbeats 1000000

set_option exponentiation.threshold 1000000000 in
private theorem visible_scale {a n g : ℕ} (ha : 0 < a) (hn : a^100000000 ≤ n)
    (hg : n^15374 < g^1000000) : a^145 < g := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 1000000 ≠ 0)).mp
  apply lt_of_le_of_lt _ hg
  have hn' : 0 < n := (Nat.pow_pos ha).trans_le hn
  apply le_trans _ (Nat.pow_le_pow_right hn' (by decide : 2 ≤ 15374))
  apply le_trans _ (Nat.pow_le_pow_left hn 2)
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right ha (by decide)

theorem visible_mark145 {n j t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t < 8) :
    ∃ s ∈ marks n j t, s ≤ t ∧ 2^145 < Nat.gcd (n-t) (j-s) := by
  obtain ⟨s,hs,hst,hg⟩ := visible_mark hij hj hbad hr ht
  exact ⟨s,hs,hst,visible_scale (by decide) (large hij hj hbad) hg⟩

theorem Poly.large_grid (P : Poly) {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hl : ∀ t : ℕ, t < 12 → ∀ s : ℕ, s < 12 → (P.val t s).natAbs ≤ 2^145)
    (hp : P.val n j = 0) (t : ℕ) (ht : t < 8) (s : ℕ) (hs : s ≤ t)
    (hg : 2^145 < Nat.gcd (n-t) (j-s)) : P.val t s = 0 := by
  have ht' : t ≤ n := by clear * - ht hij hj; omega
  have hs' : s ≤ j := by clear * - ht hs hij; omega
  have hh : t < 12 := ht.trans (by decide)
  exact Conic025.root_of_large (n:=n) (j:=j) (r:=t) (s:=s) (P:=P.val n j)
    (Q:=P.val t s) hp (P.grid_dvd ht' hs') ((hl t hh s (hs.trans_lt hh)).trans_lt hg)

private theorem four_on_free {n j : ℕ}
    (he : (marks n j 3).card + (marks n j 4).card + (marks n j 6).card +
      (marks n j 7).card = 13) :
    ∃ t ∈ ({3,4,6,7} : Finset ℕ), 3 < (marks n j t).card := by
  by_contra! h
  have := h 3 (by decide)
  have := h 4 (by decide)
  have := h 6 (by decide)
  have := h 7 (by decide)
  omega

theorem free_curve {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (he : (marks n j 3).card + (marks n j 4).card + (marks n j 6).card +
      (marks n j 7).card = 13) :
    ∃ P : Poly, P.k ≠ 0 ∧
      (∀ t : ℕ, t < 12 → ∀ s : ℕ, s < 12 → (P.val t s).natAbs ≤ 2^145) ∧
      P.val n j = 0 ∧
      (∀ t ∈ ({3,4,6,7} : Finset ℕ), ∀ s ∈ marks n j t, P.val t s = 0) ∧
      ∀ t : ℕ, t < 8 → ∀ s : ℕ, s ≤ t → 2^145 < Nat.gcd (n-t) (j-s) → P.val t s = 0 := by
  let T : Finset ℕ := {3,4,6,7}
  let L := T.sigma (marks n j)
  let S := insert (0,0) (L.image fun p ↦ (p.1,p.2))
  have count : S.card ≤ 14 := by
    have hL : L.card = 13 := by
      unfold L
      rw [card_sigma]
      simp [T]
      omega
    exact (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans hL.le) 1)
  have mem (p : ℕ × ℕ) (hp : p ∈ S) : p.1 < 8 ∧ p.2 < 8 := by
    rcases mem_insert.mp hp with rfl|hm
    · decide
    obtain ⟨⟨t,s⟩,hl,rfl⟩ := mem_image.mp hm
    obtain ⟨ht,hs⟩ := mem_sigma.mp hl
    have ht8 : t < 8 := by simp [T] at ht; omega
    exact ⟨ht8,(mark_le hij hj hbad ht8 hs).trans_lt ht8⟩
  obtain ⟨P,hne,hz,hb,hl⟩ := Box.fourteen_points (S:=S) count mem
  have h0 : P.val 0 0 = 0 := hz (0,0) (mem_insert_self ..)
  have hf : ∀ t ∈ T, ∀ s ∈ marks n j t, P.val t s = 0 := by
    intro t ht s hs
    apply hz (t,s)
    exact mem_insert_of_mem (mem_image.mpr ⟨⟨t,s⟩,mem_sigma.mpr ⟨ht,hs⟩,rfl⟩)
  have hn : 8 ≤ n ∧ j ≤ n := by clear * - hij hj; omega
  have hp := P.force145 hij hj hbad hr (hb n j hn.1 hn.2) h0 hf
  refine ⟨P,?_,hl,hp,hf,P.large_grid hij hj hl hp⟩
  intro hk
  obtain ⟨t,ht,h4⟩ := four_on_free he
  have ht8 : t < 8 := by clear * - ht; simp at ht; omega
  obtain ⟨Q,hq,heq⟩ := Poly.divide_row hne hk h4 (hf t ht)
  have hsmall := Q.row_quotient_bound t (fun x hx y hy => by
    rw [← heq]
    exact hl x hx y (hy.trans (by decide)))
  rw [heq] at hp
  exact no_small_cubic hij hj hbad hr Q hq hsmall
    ((mul_eq_zero.mp hp).resolve_left (by clear * - hn ht8; omega))

end Erdos699.Peaks.Eight.Quartic025
