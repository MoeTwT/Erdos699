module

public import Erdos699.EightSoloGridEscapeTall
import all Erdos699.EightSoloCurveOutside
import all Erdos699.EightLineCoverSmall
import all Erdos699.EightGridSupport
import Mathlib.Data.Finset.Prod

/-!
# A mark of relative weight above 48723 millionths off any quartic

Enlarge the zero set of the given quartic to fourteen grid points
when it is smaller. Otherwise retain it in full. In both cases there
is a short quartic vanishing on the resulting set. Its value at the
candidate pays for all the primes there. Among the remaining at most
twenty-two grid points, one must exceed the claimed threshold.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset Slots ShortSpan PairMass Quartic025

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ}

private def tri : Finset (ℕ × ℕ) :=
  ((range 8) ×ˢ (range 8)).filter fun p => p.2 ≤ p.1

private theorem tri_card : tri.card = 36 := by decide +kernel

private theorem tri_lt (p : ℕ × ℕ) (hp : p ∈ tri) : p.1 < 8 ∧ p.2 < 8 := by
  obtain ⟨ht,hs⟩ := mem_product.mp (mem_filter.mp hp).1
  exact ⟨mem_range.mp ht,mem_range.mp hs⟩

private theorem enlarge_zeros (P : Poly) (hne : ∃ X Y : ℤ, P.val X Y ≠ 0) :
    ∃ T ⊆ tri, 14 ≤ T.card ∧ (∀ p ∈ tri, P.val p.1 p.2 = 0 → p ∈ T) ∧
      ∃ Q : Poly, (∃ X Y : ℤ, Q.val X Y ≠ 0) ∧ (∀ p ∈ T, Q.val p.1 p.2 = 0) ∧
      (∀ n j : ℕ, 8 ≤ n → j ≤ n → (Q.val n j).natAbs ≤ 2^145*n^4) ∧
      (∀ t : ℕ, t < 12 → ∀ s : ℕ, s < 12 → (Q.val t s).natAbs ≤ 2^145) := by
  let S := tri.filter fun p => P.val p.1 p.2 = 0
  have hS : S ⊆ tri := filter_subset _ _
  have hz (p : ℕ × ℕ) (hp : p ∈ tri) (h : P.val p.1 p.2 = 0) : p ∈ S :=
    mem_filter.mpr ⟨hp,h⟩
  rcases le_total 14 S.card with h|h
  · exact ⟨S,hS,h,hz,shrink_all S (fun p hp => tri_lt p (hS hp)) P hne
      (fun _ hp => (mem_filter.mp hp).2)⟩
  obtain ⟨T,hs,ht,hc⟩ := exists_subsuperset_card_eq hS h (by rw [tri_card]; decide)
  exact ⟨T,ht,hc.ge,fun p hp h0 => hs (hz p hp h0),
    Box.fourteen_points hc.le (fun p hp => tri_lt p (ht hp))⟩

theorem quartic_grid_escape (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hnc : ∀ P : Poly, ¬SmallCurve P n j)
    (P : Poly) (hne : ∃ X Y : ℤ, P.val X Y ≠ 0) :
    ∃ t : ℕ, t < 8 ∧ ∃ s ∈ marks n j t,
      n^48723 < (Nat.gcd (n-t) (j-s))^1000000 ∧ P.val t s ≠ 0 := by
  obtain ⟨T,ht,hsize,hin,Q,hQ,hz,hb,hl⟩ := enlarge_zeros P hne
  have h0 := small_not_zero hij hj hbad hr hnc Q hQ hl
  let U := (tri \ T).filter fun p => p.2 ∈ marks n j p.1
  have hcard : U.card ≤ 22 := by
    apply (card_filter_le _ _).trans
    rw [card_sdiff_of_subset ht,tri_card]
    omega
  let g := fun p : ℕ × ℕ => Nat.gcd (n-p.1) (j-p.2)
  let M := ∏ p ∈ U, g p
  have hpos : 0 < M := by
    apply prod_pos
    intro p hp
    have := (tri_lt p (mem_sdiff.mp (mem_filter.mp hp).1).1).1
    exact Nat.gcd_pos_of_pos_left _ (by omega)
  have hd : (∏ p ∈ primes n, top n 8 p) ∣ (Q.val n j).natAbs*M := by
    apply LineCover.charge (Subset.refl _)
    intro p hm
    obtain ⟨hu,hv,hn,hy,_⟩ := point hij hj hbad hm
    have hg := Nat.dvd_gcd hn hy
    by_cases he : (n%p,j%p) ∈ T
    · have hv0 : Q.val (n%p : ℕ) (j%p : ℕ) = 0 := hz (n%p,j%p) he
      have h := Q.grid_dvd (by omega : n%p ≤ n) (by omega : j%p ≤ j)
      rw [hv0,sub_zero] at h
      exact dvd_mul_of_dvd_left (hg.trans (Int.natAbs_dvd_natAbs.mpr h)) _
    apply dvd_mul_of_dvd_right
    have htri : (n%p,j%p) ∈ tri := mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_range.mpr hu,mem_range.mpr (by omega)⟩,by dsimp; omega⟩
    have hmk : j%p ∈ marks n j (n%p) := by
      obtain ⟨hpr,h8,_⟩ := PairMass.mem hm
      exact mem_image.mpr ⟨p,mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hpr,Nat.dvd_sub_mod n,by omega⟩,h8⟩,rfl⟩
    have hu' : (n%p,j%p) ∈ U := mem_filter.mpr ⟨mem_sdiff.mpr ⟨htri,he⟩,hmk⟩
    exact hg.trans (dvd_prod_of_mem g hu')
  by_contra! hall
  have hu (p : ℕ × ℕ) (hp : p ∈ U) : g p ^ 1000000 ≤ n^48723 := by
    obtain ⟨hmem,hmk⟩ := mem_filter.mp hp
    obtain ⟨htri,ho⟩ := mem_sdiff.mp hmem
    by_contra! hh
    exact ho (hin p htri (hall p.1 (tri_lt p htri).1 p.2 hmk hh))
  have hM : M^1000000 ≤ n^1071908 := by
    unfold M
    rw [← prod_pow]
    refine (prod_le_prod (g:=fun _ => n^48723) hu).trans ?_
    rw [prod_const,← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  apply (high_four_weight hij hj hbad hM).not_ge
  exact (Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr h0) hpos) hd).trans
    (Nat.mul_le_mul_right _ (hb n j (by omega) (by omega)))

theorem no_quartic_relative (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hnc : ∀ P : Poly, ¬SmallCurve P n j)
    (P : Poly) (hne : ∃ X Y : ℤ, P.val X Y ≠ 0)
    (hl : ∀ t : ℕ, t < 8 → ∀ s : ℕ, s ≤ t → (P.val t s).natAbs^1000000 ≤ n^48723) :
    P.val n j ≠ 0 := by
  intro hp
  obtain ⟨t,ht,s,hm,hg,hne'⟩ := quartic_grid_escape hij hj hbad hr hnc P hne
  have hs := mark_le hij hj hbad ht hm
  apply hne'
  apply Conic025.root_of_large hp (P.grid_dvd (by omega : t ≤ n) (by omega : s ≤ j))
  exact lt_of_not_ge fun h => hg.not_ge ((Nat.pow_le_pow_left h _).trans (hl t ht s hs))

theorem no_quartic_high (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hnc : ∀ P : Poly, ¬SmallCurve P n j)
    (P : Poly) (hne : ∃ X Y : ℤ, P.val X Y ≠ 0)
    (hl : ∀ t : ℕ, t < 8 → ∀ s : ℕ, s ≤ t → (P.val t s).natAbs ≤ 2^24361500) :
    P.val n j ≠ 0 := by
  have hh : CyclicEight.highPlacement (residues n 3) := by
    rcases hr with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    exact Or.inr (Or.inr (Or.inl h))
  apply no_quartic_relative hij hj hbad hr hnc P hne
  intro t ht s hs
  exact GridSupport.scale_bound (by decide : 0 < 2) (hl t ht s hs)
    (CyclicEight.high_height hij hj hbad hh) (by decide)

end Erdos699.Peaks.Eight.Solo
