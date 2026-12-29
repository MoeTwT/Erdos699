module

public import Erdos699.EightFrobSmall
public import Erdos699.EightHkPairRank
import all Erdos699.EightHkNumerator
import all Erdos699.EightFourWitness
import all Erdos699.EightFourRational

/-!
# A stronger numerator estimate for the pair prices

Keep the same nonzero minor. The new local calculation permits use of
all good primes, including those no larger than the number of rows.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Pair
open Polynomial Nine FourPoint

set_option maxHeartbeats 2800000
set_option Elab.async false

theorem good_places_dvd {n k : ℕ} {w : Quad} {m : Fin 4 → ℕ} {P : ℚ[X]}
    (hin : JointSlots.Input n w) (h₀ : k < m 0) (h₂ : k < m 2)
    (hp : ∀ i, (X - C (poles i))^(m i) ∣ P - C (target n w i)) :
    ∃ e : Fin k ↪ Fin (k+2),
      let q := ((hankel (denominator poles m) P k).submatrix id e).det
      q ≠ 0 ∧ q.den.primeFactors ⊆ {2,3,7} ∧
      ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 9 < p) →
        (∏ p ∈ s, p^(best m p (k%p) - 2)) ∣ q.num.natAbs := by
  let v (i : Fin 4) : ℤ := shifts n w i
  have hd : ∀ i j, i ≠ j → nodes i - nodes j ∣ (504:ℤ) := by decide +kernel
  obtain ⟨N,hN⟩ := scaled_interpolant nodes v m hd
  let c (i : Fin 4) := scale m * v i
  obtain ⟨e,hq,hsupp,_⟩ := good_places_active hin h₀ h₂ hp
  let a := ((integralHankel nodes m N k).submatrix id e).det
  let q := ((hankel (denominator poles m) P k).submatrix id e).det
  have hscale : (a:ℚ) = (scale m:ℚ)^k * q := by
    change Int.castRingHom ℚ ((integralHankel nodes m N k).submatrix id e).det = _
    rw [RingHom.map_det_submatrix, scaled_moments (w:=w) (n:=n) hN hp]
    change ((scale m:ℚ) • (hankel (denominator poles m) P k).submatrix id e).det = _
    rw [Matrix.det_smul, Fintype.card_fin]
  refine ⟨e,hq,hsupp,fun s hs => ?_⟩
  have hv : (∏ p ∈ s, (p:ℤ)^(best m p (k%p) - 2)) ∣ q.num := by
    refine Finset.prod_dvd_of_coprime (fun p h₁ r h₂ hne => ?_) (fun p h₁ => ?_)
    · exact ((Nat.coprime_primes (hs p h₁).1 (hs r h₂).1).mpr hne).isCoprime.pow
    · rcases le_or_gt (best m p (k%p)) 2 with hl | hl
      · simp [Nat.sub_eq_zero_of_le hl]
      obtain ⟨J,hJ⟩ := exponent hl
      obtain ⟨hpr,h9⟩ := hs p h₁
      let : Fact p.Prime := ⟨hpr⟩
      apply cancel_scale hpr h9 hscale
      exact prime_power_mod (p:=p) (c:=c) e J (distinct_mod h9) h₀ h₂ hN hJ
  have hnat : ((∏ p ∈ s, p^(best m p (k%p) - 2) : ℕ) : ℤ) ∣ q.num := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using hv
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hnat

theorem good_places_mod {n k : ℕ} {w : Quad} {m : Fin 4 → ℕ} {P : ℚ[X]}
    (hin : JointSlots.Input n w) (h₀ : k < m 0) (h₂ : k < m 2)
    (hp : ∀ i, (X - C (poles i))^(m i) ∣ P - C (target n w i)) :
    ∃ e : Fin k ↪ Fin (k+2),
      let q := ((hankel (denominator poles m) P k).submatrix id e).det
      q ≠ 0 ∧ q.den.primeFactors ⊆ {2,3,7} ∧
      ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 9 < p) →
        (∏ p ∈ s, p^(best m p (k%p))) ≤ q.num.natAbs * (∏ p ∈ s, p)^2 := by
  obtain ⟨e,hq,hsupp,hv⟩ := good_places_dvd hin h₀ h₂ hp
  let q := ((hankel (denominator poles m) P k).submatrix id e).det
  refine ⟨e,hq,hsupp,fun s hs => ?_⟩
  have hnum : q.num ≠ 0 := fun h => hq (Rat.num_eq_zero.mp h)
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hnum) (hv s hs)
  refine le_trans ?_ (Nat.mul_le_mul_right _ hle)
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun p hmem => ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (hs p hmem).1.pos (by omega)

end Erdos699.Peaks.Eight.Hk.Pair
