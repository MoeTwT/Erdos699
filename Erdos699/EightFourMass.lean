module

public import Erdos699.EightFourRational
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Product bound for the numerator, optimized separately at each prime

All sixteen subsets are available at each prime. The two extra columns
account for the loss of at most two in the exponent of that prime.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Polynomial
set_option maxHeartbeats 1800000

def raw (m : Fin 4 → ℕ) (p k : ℕ) (J : Finset (Fin 4)) :=
  let a := ∑ i ∈ J, m i % p
  let l := (∑ i, (m i / p + if i ∈ J then 0 else 1)) - 1
  min (k-a) ((∑ i, m i) - (a + p*l + k))

def best (m : Fin 4 → ℕ) (p k : ℕ) := Finset.univ.sup (raw m p k)

theorem exponent {m : Fin 4 → ℕ} {p k : ℕ} (h : 2 < best m p k) :
    ∃ J, enough m p k (best m p k - 2) J := by
  obtain ⟨J,_,he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (raw m p k)
  refine ⟨J,?_⟩
  unfold best at h ⊢
  rw [he] at h ⊢
  simp only [enough, raw] at h ⊢
  omega

theorem prime_product {n k : ℕ} {m : Fin 4 → ℕ} {P : ℚ[X]} (hn : 2 ≤ n)
    (hm : ∀ i, k < m i) (hp : ∀ i, (X - C (poles i))^(m i) ∣ P - C (values n i)) :
    ∃ e : Fin k ↪ Fin (k+2),
      let q := ((hankel (denominator poles m) P k).submatrix id e).det
      q ≠ 0 ∧ ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 9 < p) →
        (∏ p ∈ s, p^(best m p k)) ≤ q.num.natAbs * (∏ p ∈ s, p)^2 := by
  obtain ⟨e,he,hd⟩ := numerator hn hm hp
  let q := ((hankel (denominator poles m) P k).submatrix id e).det
  refine ⟨e,he,fun s hs => ?_⟩
  have hnum : q.num ≠ 0 := fun h => he (Rat.num_eq_zero.mp h)
  have hv : (∏ p ∈ s, (p:ℤ)^(best m p k - 2)) ∣ q.num := by
    refine Finset.prod_dvd_of_coprime (fun p h₁ r h₂ hne => ?_) (fun p h₁ => ?_)
    · exact ((Nat.coprime_primes (hs p h₁).1 (hs r h₂).1).mpr hne).isCoprime.pow
    · rcases le_or_gt (best m p k) 2 with hl | hl
      · simp [Nat.sub_eq_zero_of_le hl]
      obtain ⟨J,hJ⟩ := exponent hl
      exact hd p (hs p h₁).1 (hs p h₁).2 _ J hJ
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

end Erdos699.Peaks.Eight.FourPoint
