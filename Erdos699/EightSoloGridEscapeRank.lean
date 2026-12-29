module

public import Erdos699.EightSoloNoQuartic
public import Erdos699.EightSoloGridEscapeWeight
import all Erdos699.EightSoloCurveRows
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Fifteen independent marks of weight greater than 48723 millionths

Select at most fifteen rows that test every integral coefficient vector.
A nonzero quartic would vanish on any smaller family.
The fifteen selected evaluations determine the coefficients uniquely.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset ShortSpan Quartic025

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ}

def superMarks (n j t : ℕ) : Finset ℕ :=
  (marks n j t).filter fun s => n^48723 < (Nat.gcd (n-t) (j-s))^1000000

def superPoints (n j : ℕ) : Finset (ℕ × ℕ) :=
  ((range 8).sigma (superMarks n j)).image fun p => (p.1,p.2)

theorem mem_superPoints {p : ℕ × ℕ} :
    p ∈ superPoints n j ↔ p.1 < 8 ∧ p.2 ∈ superMarks n j p.1 := by
  constructor
  · intro h
    obtain ⟨⟨t,s⟩,hm,rfl⟩ := mem_image.mp h
    obtain ⟨ht,hs⟩ := mem_sigma.mp hm
    exact ⟨mem_range.mp ht,hs⟩
  rintro ⟨ht,hs⟩
  exact mem_image.mpr ⟨⟨p.1,p.2⟩,mem_sigma.mpr ⟨mem_range.mpr ht,hs⟩,rfl⟩

/-- The quartic evaluation matrix has trivial kernel over the integers. -/
def QuarticRank (T : Finset (ℕ × ℕ)) : Prop :=
  ∀ a : Fin 15 → ℤ, (∀ p ∈ T, ∑ i, Box.mono p.1 p.2 i * a i = 0) → ∀ i, a i = 0

theorem QuarticRank.unique {T : Finset (ℕ × ℕ)} (h : QuarticRank T)
    (a b : Fin 15 → ℤ)
    (he : ∀ p ∈ T, ∑ i, Box.mono p.1 p.2 i * a i = ∑ i, Box.mono p.1 p.2 i * b i) :
    a = b := by
  have hz (p : ℕ × ℕ) (hp : p ∈ T) : ∑ i, Box.mono p.1 p.2 i * (a i - b i) = 0 := by
    simp only [mul_sub,sum_sub_distrib,he p hp,sub_self]
  funext i
  exact sub_eq_zero.mp (h (fun k => a k - b k) hz i)

theorem select_full_rank {S : Finset (ℕ × ℕ)}
    (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (hex : ∀ P : Poly, (∃ X Y : ℤ, P.val X Y ≠ 0) → ∃ p ∈ S, P.val p.1 p.2 ≠ 0) :
    ∃ T ⊆ S, T.card = 15 ∧ QuarticRank T := by
  let W := fun p : ℕ × ℕ => Box.mono p.1 p.2
  obtain ⟨T,ht,hc,hspan⟩ := Box.select_rows S (univ : Finset (Fin 15)) W
  have ev (P : Poly) (p : ℕ × ℕ) :
      ∑ i, W p i * P.vector i = P.val p.1 p.2 :=
    (sum_congr rfl fun _ _ => mul_comm _ _).trans (P.val_vector _ _).symm
  refine ⟨T,ht,le_antisymm (hc.trans (by decide +kernel)) ?_,?_⟩
  · by_contra! h
    obtain ⟨P,hne,hz,_,_⟩ := Box.fourteen_points (Nat.le_of_lt_succ h)
      (fun p hp => hg p (ht hp))
    obtain ⟨p,hp,h0⟩ := hex P hne
    exact h0 ((ev P p).symm.trans
      (hspan P.vector (fun q hq => (ev P q).trans (hz q hq)) p hp))
  intro a ha i
  by_contra hne
  obtain ⟨p,hp,h0⟩ := hex (Box.pack a)
    (Poly.exists_ne_zero (Box.pack_ne (a:=a) ⟨i,hne⟩))
  apply h0
  rw [Box.val_pack]
  exact (sum_congr rfl fun _ _ => mul_comm _ _).trans (hspan a ha p hp)

theorem super_escape (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (P : Poly) (hne : ∃ X Y : ℤ, P.val X Y ≠ 0) :
    ∃ p ∈ superPoints n j, P.val p.1 p.2 ≠ 0 := by
  obtain ⟨t,ht,s,hm,hg,hne'⟩ :=
    quartic_grid_escape hij hj hbad hr (no_small_curve hij hj hbad hr) P hne
  exact ⟨(t,s),mem_superPoints.mpr ⟨ht,mem_filter.mpr ⟨hm,hg⟩⟩,hne'⟩

theorem super_rank (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    ∃ T ⊆ superPoints n j, T.card = 15 ∧ QuarticRank T := by
  refine select_full_rank ?_ (super_escape hij hj hbad hr)
  intro p hp
  obtain ⟨ht,hs⟩ := mem_superPoints.mp hp
  exact ⟨ht,(mark_le hij hj hbad ht (mem_filter.mp hs).1).trans_lt ht⟩

theorem fifteen_super (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    15 ≤ ∑ t ∈ range 8, (superMarks n j t).card := by
  obtain ⟨T,ht,hc,_⟩ := super_rank hij hj hbad hr
  exact hc.ge.trans ((card_le_card ht).trans (card_image_le.trans_eq (card_sigma _ _)))

theorem no_relative_quartic (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (P : Poly) (hne : ∃ X Y : ℤ, P.val X Y ≠ 0)
    (hl : ∀ t : ℕ, t < 8 → ∀ s : ℕ, s ≤ t → (P.val t s).natAbs^1000000 ≤ n^48723) :
    P.val n j ≠ 0 :=
  no_quartic_relative hij hj hbad hr (no_small_curve hij hj hbad hr) P hne hl

theorem no_high_quartic (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (P : Poly) (hne : ∃ X Y : ℤ, P.val X Y ≠ 0)
    (hl : ∀ t : ℕ, t < 8 → ∀ s : ℕ, s ≤ t → (P.val t s).natAbs ≤ 2^24361500) :
    P.val n j ≠ 0 :=
  no_quartic_high hij hj hbad hr (no_small_curve hij hj hbad hr) P hne hl

end Erdos699.Peaks.Eight.Solo
