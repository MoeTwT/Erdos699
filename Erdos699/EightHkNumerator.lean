module

public import Erdos699.EightFourMass
public import Erdos699.EightFourLocalDen
public import Erdos699.EightJointSlots
import all Erdos699.EightFourWitness
import all Erdos699.EightFourRational
import all Erdos699.EightFourLocalDen
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# One minor for arbitrary positions of the three prime powers

Only the contact values change. The same integral scale and rank estimates
are used for all placements of the primes.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk
open Polynomial Nine FourPoint
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

/-- The three nonzero values are chosen independently at the three small primes. -/
def shifts (n : ℕ) (w : Quad) : Fin 4 → ℕ := ![0,n-w.d,n-w.a,n-w.b]

def target (n : ℕ) (w : Quad) (i : Fin 4) : ℚ := shifts n w i

private theorem scaled_moments {m : Fin 4 → ℕ} {n : ℕ} {w : Quad} {N : ℤ[X]} {P : ℚ[X]}
    (hn : ∀ i, (X - C (nodes i))^(m i) ∣ N - C (scale m * (shifts n w i:ℤ)))
    (hp : ∀ i, (X - C (poles i))^(m i) ∣ P - C (target n w i)) (k : ℕ) :
    (integralHankel nodes m N k).map (Int.castRingHom ℚ) =
      (scale m : ℚ) • hankel (denominator poles m) P k := by
  let φ := Int.castRingHom ℚ
  let z : ℚ := scale m
  let D := denominator poles m
  have ht : φ ∘ nodes = poles := by
    funext i
    fin_cases i <;> norm_num [φ, nodes, locations, poles]
  have hc : φ ∘ (fun i => scale m * (shifts n w i:ℤ)) = fun i => z * target n w i := by
    funext i
    simp [φ, z, target]
  have hv : D ∣ N.map φ - C z * P := by
    have hi := contact_map (c:=fun i => scale m * (shifts n w i:ℤ)) φ hn
    rw [ht, hc] at hi
    refine Finset.prod_dvd_of_coprime
      (fun a _ b _ h => (pairwise_coprime_X_sub_C poles_injective h).pow) (fun i _ => ?_)
    have h := hi i
    rw [map_mul] at h
    rw [show N.map φ - C z * P = N.map φ - C z * C (target n w i) -
      C z * (P - C (target n w i)) by ring]
    exact dvd_sub h ((hp i).mul_left _)
  rw [integral_map, ht]
  ext i j
  change moment D (N.map φ) (i.val+j.val) = z * moment D P (i.val+j.val)
  have he : D ∣ X^(i.val+j.val) * N.map φ - X^(i.val+j.val) * (C z * P) := by
    rw [← mul_sub]
    exact hv.mul_left _
  rw [moment, moment, modByMonic_eq_of_dvd_sub (monic_denominator poles m) he,
    mul_left_comm _ (C z), ← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul, coeff_C_mul]

theorem good_places {n k : ℕ} {w : Quad} {m : Fin 4 → ℕ} {P : ℚ[X]}
    (hin : JointSlots.Input n w) (hm : ∀ i, k < m i)
    (hp : ∀ i, (X - C (poles i))^(m i) ∣ P - C (target n w i)) :
    ∃ e : Fin k ↪ Fin (k+2),
      let q := ((hankel (denominator poles m) P k).submatrix id e).det
      q ≠ 0 ∧ q.den.primeFactors ⊆ {2,3,7} ∧
      ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 9 < p) →
        (∏ p ∈ s, p^(best m p k)) ≤ q.num.natAbs * (∏ p ∈ s, p)^2 := by
  let v (i : Fin 4) : ℤ := shifts n w i
  have hd : ∀ i j, i ≠ j → nodes i - nodes j ∣ (504:ℤ) := by decide +kernel
  obtain ⟨N,hN⟩ := scaled_interpolant nodes v m hd
  let c (i : Fin 4) := scale m * v i
  have hc : c 0 ≠ c 1 := by
    have hs : scale m ≠ 0 := by unfold scale; positivity
    have hw : w.d ≤ 7 := hin.small.2.2.2
    have h14 := hin.hn14
    change scale m * ((0:ℕ):ℤ) ≠ scale m * ((n-w.d:ℕ):ℤ)
    exact fun he => (by omega : ((0:ℕ):ℤ) ≠ ((n-w.d:ℕ):ℤ)) (mul_left_cancel₀ hs he)
  obtain ⟨e,he⟩ := integral_minor distinct_int hc hm hN
  let a := ((integralHankel nodes m N k).submatrix id e).det
  let q := ((hankel (denominator poles m) P k).submatrix id e).det
  have hscale : (a:ℚ) = (scale m:ℚ)^k * q := by
    change Int.castRingHom ℚ ((integralHankel nodes m N k).submatrix id e).det = _
    rw [RingHom.map_det_submatrix, scaled_moments (w:=w) (n:=n) hN hp]
    change ((scale m:ℚ) • (hankel (denominator poles m) P k).submatrix id e).det = _
    rw [Matrix.det_smul, Fintype.card_fin]
  have hq : q ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hscale
    exact he (by exact_mod_cast hscale : a = 0)
  refine ⟨e,hq,Local.supported hscale,fun s hs => ?_⟩
  have hnum : q.num ≠ 0 := fun h => hq (Rat.num_eq_zero.mp h)
  have hv : (∏ p ∈ s, (p:ℤ)^(best m p k - 2)) ∣ q.num := by
    refine Finset.prod_dvd_of_coprime (fun p h₁ r h₂ hne => ?_) (fun p h₁ => ?_)
    · exact ((Nat.coprime_primes (hs p h₁).1 (hs r h₂).1).mpr hne).isCoprime.pow
    · rcases le_or_gt (best m p k) 2 with hl | hl
      · simp [Nat.sub_eq_zero_of_le hl]
      obtain ⟨J,hJ⟩ := exponent hl
      obtain ⟨hpr,h9⟩ := hs p h₁
      let : Fact p.Prime := ⟨hpr⟩
      apply cancel_scale hpr h9 hscale
      exact prime_power (p:=p) (c:=c) e (fun i => m i / p) (fun i => m i % p) J
        (distinct_mod h9) (fun i => (Nat.div_add_mod _ _).symm)
        (fun i => Nat.mod_lt _ hpr.pos) hN hJ.1 hJ.2
  have hnat : ((∏ p ∈ s, p^(best m p k - 2) : ℕ) : ℤ) ∣ q.num := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using hv
  have hle : (∏ p ∈ s, p^(best m p k - 2)) ≤ q.num.natAbs := by
    apply Nat.le_of_dvd (Int.natAbs_pos.mpr hnum)
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hnat
  refine le_trans ?_ (Nat.mul_le_mul_right _ hle)
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun p hmem => ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (hs p hmem).1.pos (by omega)

end Erdos699.Peaks.Eight.Hk
