module

public import Erdos699.EightFourIntegral
public import Erdos699.EightFourLift
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# One nonzero integer and simultaneous good-prime divisibilities

All primes greater than nine use the same interpolating polynomial
and the same maximal minor. The auxiliary scale is supported on 2, 3
and 7. No upper bound for the determinant is asserted here.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Polynomial
set_option maxHeartbeats 2000000

def locations : Fin 4 → ℕ := ![0,7,8,9]

def nodes (i : Fin 4) : ℤ := locations i

def data (n : ℕ) : Fin 4 → ℤ := ![0,(n:ℤ)-1,(n:ℤ)-2,n]

def scale (m : Fin 4 → ℕ) := ((504:ℤ)^(∑ a, m a))^(∑ a, m a)

private theorem distinct : Function.Injective locations := by
  unfold Function.Injective
  decide +kernel

private theorem distinct_int : Function.Injective nodes := by
  intro i j he
  exact distinct (Int.ofNat_inj.mp he)

private theorem distinct_mod {p : ℕ} (hp : 9 < p) :
    Function.Injective (fun i => (nodes i : ZMod p)) := by
  have h (i : Fin 4) : locations i < p :=
    lt_of_le_of_lt ((by decide +kernel : ∀ j, locations j ≤ 9) i) hp
  intro i j he
  have hc := congrArg ZMod.val he
  simp only [nodes, Int.cast_natCast, ZMod.val_natCast_of_lt (h i), ZMod.val_natCast_of_lt (h j)] at hc
  exact distinct hc

def enough (m : Fin 4 → ℕ) (p k b : ℕ) (J : Finset (Fin 4)) : Prop :=
  let a := ∑ i ∈ J, m i % p
  let l := (∑ i, (m i / p + if i ∈ J then 0 else 1)) - 1
  a + b ≤ k ∧ a + p*l + b + k + 2 ≤ ∑ i, m i

theorem simultaneous {n k : ℕ} {m : Fin 4 → ℕ} (hn : 2 ≤ n) (hm : ∀ i, k < m i) :
    ∃ (N : ℤ[X]) (e : Fin k ↪ Fin (k+2)),
      (∀ i, (X - C (nodes i))^(m i) ∣ N - C (scale m * data n i)) ∧
      let Δ := ((integralHankel nodes m N k).submatrix id e).det
      Δ ≠ 0 ∧ ∀ p : ℕ, p.Prime → 9 < p → ∀ b J, enough m p k b J → (p:ℤ)^b ∣ Δ := by
  have hd : ∀ i j, i ≠ j → nodes i - nodes j ∣ (504:ℤ) := by decide +kernel
  obtain ⟨N,hN⟩ := scaled_interpolant nodes (data n) m hd
  let c (i : Fin 4) := scale m * data n i
  have hc : c 0 ≠ c 1 := by
    change scale m * 0 ≠ scale m * ((n:ℤ)-1)
    have hs : scale m ≠ 0 := by unfold scale; positivity
    exact fun he => (by omega : (0:ℤ) ≠ (n:ℤ)-1) (mul_left_cancel₀ hs he)
  obtain ⟨e,he⟩ := integral_minor distinct_int hc hm hN
  refine ⟨N,e,hN,he,?_⟩
  intro p hpr hp b J hb
  let : Fact p.Prime := ⟨hpr⟩
  exact prime_power (p:=p) (c:=c) e (fun i => m i / p) (fun i => m i % p) J
    (distinct_mod hp) (fun i => (Nat.div_add_mod _ _).symm)
    (fun i => Nat.mod_lt _ hpr.pos) hN hb.1 hb.2


/-- All the good prime factors can be used at the same time, with independent
choices of the subset of points and the exponent at each prime. -/
theorem product_bound {n k : ℕ} {m : Fin 4 → ℕ} (hn : 2 ≤ n) (hm : ∀ i, k < m i) :
    ∃ (N : ℤ[X]) (e : Fin k ↪ Fin (k+2)),
      (∀ i, (X - C (nodes i))^(m i) ∣ N - C (scale m * data n i)) ∧
      let Δ := ((integralHankel nodes m N k).submatrix id e).det
      Δ ≠ 0 ∧ ∀ (s : Finset ℕ) (b : ℕ → ℕ),
        (∀ p ∈ s, p.Prime ∧ 9 < p ∧ (b p = 0 ∨ ∃ J, enough m p k (b p) J)) →
        ∏ p ∈ s, p^(b p) ≤ Δ.natAbs := by
  obtain ⟨N,e,hN,he,hp⟩ := simultaneous hn hm
  refine ⟨N,e,hN,he,fun s b h => ?_⟩
  let Δ := ((integralHankel nodes m N k).submatrix id e).det
  have hd : (∏ p ∈ s, (p:ℤ)^(b p)) ∣ Δ := by
    refine Finset.prod_dvd_of_coprime (fun p h₁ q h₂ hne => ?_) (fun p h₁ => ?_)
    · exact ((Nat.coprime_primes (h p h₁).1 (h q h₂).1).mpr hne).isCoprime.pow
    · obtain ⟨hpr,h9,hb⟩ := h p h₁
      rcases hb with hb|⟨J,hJ⟩
      · simp [hb]
      exact hp p hpr h9 _ J hJ
  have hv : ((∏ p ∈ s, p^(b p) : ℕ) : ℤ) ∣ Δ := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using hd
  apply Nat.le_of_dvd (Int.natAbs_pos.mpr he)
  simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs.mpr hv)

end Erdos699.Peaks.Eight.FourPoint
