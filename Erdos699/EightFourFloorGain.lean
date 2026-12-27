module

public import Erdos699.EightFourFloorMass
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A factorial lower bound for the four-pole numerator

At each prime power the rank is divided by the number of rows. Clearing
that denominator before summing preserves the integer floor test. The
same entropy estimate as for the adjacent Padé forms then applies.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Floor
open Erdos699.Seven.Analytic Finset Real

set_option Elab.async false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1000000000

def Test (P B : List Rated) (C : List Tail) (m : Fin 4 → ℕ) (S k N d : ℕ) :=
  ∀ q : ℕ, 1 < q →
    k * floors (Seven.Analytic.raw P) N q ≤
      k * (floors (Seven.Analytic.raw B) N q + costs C N q) + d * hit m S k q

theorem gain {m : Fin 4 → ℕ} {S k U d L t h r : ℕ}
    {P B : List Rated} {C : List Tail} {rate : ℚ}
    (cut : Sharp.Cut rate) (hb : Sharp.budget P B C U d L t h rate) (hr : t ≤ r)
    (hc : Test P B C m S k (U*r) d) :
    (k:ℝ) * (1 + log ((U*r:ℕ):ℝ) + r * log L) ≤
      mass (U*r) (fun q => (hit m S k q : ℝ)) := by
  have hg := Sharp.log_gain hb hr
  obtain ⟨hs,hd,_,ht,hx,hp,hn,htl,he,_⟩ := hb
  simp only [List.all_eq_true, decide_eq_true_eq] at hp hn htl
  have hp' := (Sharp.floor_bound hp hs ht hr hx).1
  have hn' := (Sharp.floor_bound hn hs ht hr hx).2
  have ht' := cut htl (U*r)
  have h₀ : mass (U*r) (fun q => k * (floors (Seven.Analytic.raw P) (U*r) q:ℝ)) ≤
      mass (U*r) (fun q => k * ((floors (Seven.Analytic.raw B) (U*r) q:ℝ) +
        (costs C (U*r) q:ℝ)) + d*(hit m S k q:ℝ)) :=
    mass_mono (fun q hq => by exact_mod_cast hc q hq)
  rw [mass_mul, mass_add, mass_mul, mass_add, mass_mul] at h₀
  rw [he] at hp'
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (d:ℝ))
  linarith only [h₀, mul_le_mul_of_nonneg_left hp' hk, mul_le_mul_of_nonneg_left hn' hk,
    mul_le_mul_of_nonneg_left ht' hk, mul_le_mul_of_nonneg_left hg hk]

theorem numerator_bound {m : Fin 4 → ℕ} {S k U d L t h r A : ℕ}
    {P B : List Rated} {C : List Tail} {rate : ℚ}
    (cut : Sharp.Cut rate) (hb : Sharp.budget P B C U d L t h rate) (hr : t ≤ r)
    (hc : Test P B C m S k (U*r) d)
    (hS : 0 < S) (hN : S ≤ U*r) (hk : 9 ≤ k) (ha : 0 < A)
    (hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 9 < p) →
      (∏ p ∈ s, p^(best m p k)) ≤ A * (∏ p ∈ s, p)^2) :
    (k:ℝ) * (1 + log ((U*r:ℕ):ℝ) + r * log L) ≤
      log (A:ℝ) + 2 * log (Nat.lcmUpto S : ℝ) +
        2 * (k:ℝ) * log (Nat.lcmUpto S.sqrt : ℝ) :=
  (gain cut hb hr hc).trans (mass_bound hS hN hk ha hprod)

private theorem lcm (n : ℕ) :
    log (Nat.lcmUpto n : ℝ) ≤ 1082/1000 * (n:ℝ) := by
  refine (Cheb39.lcm_sharp n).trans ?_
  have he : (Cheb39.rate:ℝ) = 39/25 := by norm_num [Cheb39.rate]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) n),
    Nat.cast_nonneg (α:=ℝ) n]

private theorem fees {S k : ℕ} (hs : 50000000 ≤ S) (hk : 2160000 ≤ k) :
    2 * log (Nat.lcmUpto S : ℝ) + 2 * (k:ℝ) * log (Nat.lcmUpto S.sqrt : ℝ) ≤
      308/1000000 * k * (S:ℝ) := by
  have hu : 7071 ≤ S.sqrt := Nat.le_sqrt'.mpr (by omega)
  have hx : 7071 * S.sqrt ≤ S :=
    (Nat.mul_le_mul_right _ hu).trans (Nat.sqrt_le _)
  have hy : (7071:ℝ) * S.sqrt ≤ S := by exact_mod_cast hx
  have hk' : (2160000:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 := Nat.cast_nonneg (α:=ℝ) k
  have hs0 := Nat.cast_nonneg (α:=ℝ) S
  linarith only [lcm S, mul_le_mul_of_nonneg_left (lcm S.sqrt) hk0,
    mul_le_mul_of_nonneg_left hy hk0, mul_le_mul_of_nonneg_right hk' hs0, hs0]

/-- The floor certificate with base 70 and scale 10,000 used at the last four-pole row. -/
theorem explicit_bound {m : Fin 4 → ℕ} {r A : ℕ}
    {P B : List Rated} {C : List Tail}
    (hb : Sharp.budget P B C 700000 100000000000 (2^893) 5000 34 (39/50))
    (hr : 5000 ≤ r)
    (hc : Test P B C m (10000*r) (432*r) (700000*r) 100000000000)
    (ha : 0 < A)
    (hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 9 < p) →
      (∏ p ∈ s, p^(best m p (432*r))) ≤ A * (∏ p ∈ s, p)^2) :
    61580/1000000 * ((432*r:ℕ):ℝ) * ((10000*r:ℕ):ℝ) ≤ log (A:ℝ) := by
  have hg := numerator_bound Sharp.sharp39 hb hr hc (by omega) (by omega) (by omega) ha hprod
  have hf := fees (S:=10000*r) (k:=432*r) (by omega) (by omega)
  have hlog : 0 ≤ log ((700000*r:ℕ):ℝ) := log_nonneg (by
    exact_mod_cast (show 1 ≤ 700000*r by omega))
  have h₂ := mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (show (0:ℝ) ≤ ((432*r:ℕ):ℝ) * r by positivity)
  have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (432*r)) hlog
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow] at hg
  have h₁ := Nat.cast_nonneg (α:=ℝ) (432*r)
  have h₀ : (0:ℝ) ≤ ((432*r:ℕ):ℝ) * r := by positivity
  push_cast at hg hf h₂ hn h₁ h₀ ⊢
  linarith only [hg,hf,h₂,hn,h₁,h₀]

end Erdos699.Peaks.Eight.FourPoint.Floor
