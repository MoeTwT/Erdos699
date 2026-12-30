module

public import Erdos699.EightFocusSlopes
public import Erdos699.EightTwentySeven5102

/-! # Counting extra primes in two distinct cells

Every strong mark is the label of a prime at its full depth. Removing
all primes in two cells therefore loses at most two strong marks,
even if either of the two labels is absent from the set of marks.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Outer
open Finset Slots Residual Solo Conic025
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 1000000000

private theorem strong_labels {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    points n j ⊆ ((n.choose 8).primeFactors.filter (fun p => 8 ≤ p)).image
      (fun p => (slot n p, j % top n 8 p)) := by
  rintro ⟨t,s⟩ hm
  obtain ⟨ht,hs⟩ := mem_points.mp hm
  change t < 8 at ht
  change s ∈ strongMarks n j t at hs
  obtain ⟨p,hl,hjp⟩ := mem_image.mp (mem_filter.mp hs).1
  obtain ⟨hp,h8⟩ := mem_filter.mp hl
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have hp8 : 8 < p := lt_of_le_of_ne h8 (by rintro rfl; exact absurd hp (by decide))
  have hr : n % p = t :=
    Eq.trans ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hd).symm (Nat.mod_eq_of_lt (by omega))
  have hc : p ∣ n.choose 8 := by
    apply E699B3.dvd_choose_of_digit (e := 1) hp (by omega) (by decide)
    rwa [pow_one,hr,Nat.mod_eq_of_lt hp8]
  have hn := Nat.choose_ne_zero (by omega : 8 ≤ n)
  have he : 0 < depth n 8 p :=
    ((hp.dvd_iff_one_le_factorization hn).mp hc).trans (short_valuation (by omega : 8 < n) hp)
  have hq : p ∣ top n 8 p := dvd_pow_self _ he.ne'
  have hslt := slot_lt n p
  have hjt := (LiftDigit.label_of_top hij hj hbad hp hp8 hslt (slot_dvd n p) he).2.1
  have hn' : n % p = slot n p := by
    rw [← Nat.mod_mod_of_dvd n hq]
    exact Nat.mod_eq_of_lt (hslt.trans hp8)
  have hj' : j % p = j % top n 8 p := by
    rw [← Nat.mod_mod_of_dvd j hq]
    exact Nat.mod_eq_of_lt (hjt.trans_lt (hslt.trans hp8))
  exact mem_image.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hc,hn⟩,h8⟩,
    Prod.ext (hn'.symm.trans hr) (hj'.symm.trans hjp)⟩

private theorem two_fibers (S X Y : Finset ℕ) (f : ℕ → ℕ × ℕ) {x y : ℕ × ℕ}
    (hne : x ≠ y) (hx : X ⊆ S) (hy : Y ⊆ S)
    (hfx : ∀ p ∈ X, f p = x) (hfy : ∀ p ∈ Y, f p = y) :
    (S.image f).card + X.card + Y.card ≤ S.card + 2 := by
  have hd : Disjoint X Y :=
    disjoint_left.mpr fun p h₁ h₂ => hne ((hfx p h₁).symm.trans (hfy p h₂))
  have hr := card_sdiff_add_card_eq_card (union_subset hx hy)
  rw [card_union_of_disjoint hd] at hr
  let T := S \ (X ∪ Y)
  have hsub : S.image f ⊆ insert x (insert y (T.image f)) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    by_cases hu : p ∈ X ∪ Y
    · rcases mem_union.mp hu with h|h
      · exact mem_insert.mpr (Or.inl (hfx p h))
      exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl (hfy p h))))
    exact mem_insert_of_mem (mem_insert_of_mem
      (mem_image.mpr ⟨p,mem_sdiff.mpr ⟨hp,hu⟩,rfl⟩))
  have h₁ := (card_le_card hsub).trans (card_insert_le _ _)
  have h₂ := card_insert_le y (T.image f)
  have h₃ : (T.image f).card ≤ T.card := card_image_le
  change T.card + (X.card + Y.card) = S.card at hr
  omega

theorem prime_surplus {n j t s a b : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hneq : (t,s) ≠ (a,b))
    (hx : 3 < (Focus.slopes n j t s).card) (hy : 2 < (Focus.slopes n j a b).card) :
    32 ≤ ((n.choose 8).primeFactors.filter (fun p => 8 ≤ p)).card := by
  let S := (n.choose 8).primeFactors.filter (fun p => 8 ≤ p)
  let f := fun p => (slot n p, j % top n 8 p)
  have hsub (u v : ℕ) : cellSet n j u v ⊆ S := by
    intro p hp
    obtain ⟨hpf,h8⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1
    exact mem_filter.mpr ⟨hpf,h8.le⟩
  have hmap (u v : ℕ) : ∀ p ∈ cellSet n j u v, f p = (u,v) := by
    intro p hp
    obtain ⟨_,_,ht,hs⟩ := cell_prime hp
    exact Prod.ext ht hs
  have hcount := two_fibers S _ _ f hneq (hsub t s) (hsub a b) (hmap t s) (hmap a b)
  have hs : 27 ≤ (S.image f).card :=
    (twenty_seven_strong_5102 hij hj hbad hr).trans
      ((points_card n j).ge.trans (card_le_card (strong_labels hij hj hbad)))
  have hX : 3 < (cellSet n j t s).card := hx.trans_le card_image_le
  have hY : 2 < (cellSet n j a b).card := hy.trans_le card_image_le
  change 32 ≤ S.card
  omega

end Erdos699.Peaks.Eight.Quint.Pencil.Outer
