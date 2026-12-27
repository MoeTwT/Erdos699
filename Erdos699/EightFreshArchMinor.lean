module

public import Erdos699.EightFreshArchAssembly
public import Erdos699.EightFreshArchSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Logarithmic upper bound for a nonzero complex minor

The analytic hypothesis is a one-variable point selection bound for
the moment functional. All three lines, the choice of their sizes,
the supporting inequalities and the remainder estimates are combined
before passing to the logarithm of the minor.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.FreshArch
open Polynomial Real Finset
open Erdos699.Peaks.Eight.Hk (amplitudes amplitudes_pos)
set_option maxHeartbeats 3000000
set_option Elab.async false

private theorem combined {n R : ℕ} {m : Fin 4 → ℕ} {l : Fin 3 → ℕ}
    (hn : 2 ≤ n) (hR : 5000 ≤ R) (hu : log n < 12400*((R:ℝ)+1))
    (h0 : m 0 = 2500*R) (h1 : m 1 = 2500*R) (h2 : m 2 = 2500*R) (h3 : m 3 = 2500*R)
    (hl : ∑ i, l i = 250*R) :
    let Z := ∏ i, (6 * amplitudes n i) ^ l i *
      groupCost (q i) (r i) (ρ i) pole m (250*R) (l i) (L R i)
    0 < Z ∧ log Z ≤ ((250*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ) * (-271840/1000000) +
      ((250*R:ℕ):ℝ) * (log 6 + 12400 + 13/6 + 2*log ((10000*R:ℕ):ℝ)) := by
  have hpos (i : Fin 3) : 0 < (6 * amplitudes n i) ^ l i *
      groupCost (q i) (r i) (ρ i) pole m (250*R) (l i) (L R i) :=
    mul_pos (pow_pos (mul_pos (by norm_num) (amplitudes_pos hn i)) _)
      (groupCost_positive (line_r_pos i) (rho_pos i) _ _ _ _ _ _)
  have hc (i : Fin 3) : l i ≤ 250*R :=
    (single_le_sum (f:=l) (fun j _ => Nat.zero_le (l j)) (mem_univ i)).trans_eq hl
  refine ⟨prod_pos (fun i _ => hpos i),?_⟩
  rw [log_prod (fun i _ => (hpos i).ne')]
  have hb := sum_le_sum (s:=univ) fun i _ => one_line hn hR hu h0 h1 h2 h3 i (hc i)
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← Nat.cast_sum, hl] at hb
  refine hb.trans (add_le_add ?_ le_rfl)
  have hs := support (fun i => (l i:ℝ)/((10000*R:ℕ):ℝ)) (fun _ => by positivity)
    (proportions hR hl)
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg ((10000*R:ℕ):ℝ))).trans (le_of_eq ?_)
  rw [← size_mu R]
  ring

private theorem finish {k S : ℕ} {x Z : ℝ} (hk : 1 ≤ k) (hs : 50000000 ≤ S)
    (hx : 0 < x) (hz : 0 < Z) (hb : (k.factorial:ℝ) * x ≤ 2 * 121^k * Z)
    (hv : log Z ≤ (k:ℝ)*S*(-271840/1000000) +
      (k:ℝ) * (log 6 + 12400 + 13/6 + 2*log S)) :
    log x ≤ -(271590/1000000) * (k:ℝ) * S := by
  have hf : (1:ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  have he := log_le_log hx ((le_mul_of_one_le_left hx.le hf).trans hb)
  rw [log_mul (by positivity) hz.ne', log_mul (by norm_num) (by positivity), log_pow] at he
  have he₁ := mul_le_mul_of_nonneg_left (overhead (S:=(S:ℝ)) (by exact_mod_cast hs))
    (Nat.cast_nonneg (α:=ℝ) k)
  have he₂ : log 2 ≤ k*log 2 := le_mul_of_one_le_left (log_nonneg (by norm_num))
    (by exact_mod_cast hk)
  have hv₀ : (0:ℝ) ≤ (k:ℝ)*S := by positivity
  linarith only [he,he₁,he₂,hv,hv₀]

theorem minor_log_sharp {n R : ℕ} {m : Fin 4 → ℕ} (D P : ℂ[X])
    (e : Fin (250*R) ↪ Fin (250*R+2))
    (hn : 2 ≤ n) (hR : 5000 ≤ R) (hu : log n < 12400*((R:ℝ)+1))
    (h0 : m 0 = 2500*R) (h1 : m 1 = 2500*R) (h2 : m 2 = 2500*R) (h3 : m 3 = 2500*R)
    (ht : ∀ Q : ℂ[X], Q.natDegree ≤ 2*(250*R) → ∃ i : Fin 3, ∃ y : ℝ,
      ‖((Q*P) %ₘ D).coeff (D.natDegree-1)‖ ≤
        ‖lineSample (q i) (r i) (amplitudes n i) pole m y * Q.eval (linePoint (q i) y)‖)
    (hne : ((hankel D P (250*R)).submatrix id e).det ≠ 0) :
    log ‖((hankel D P (250*R)).submatrix id e).det‖ ≤
      -(271590/1000000) * ((250*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ) := by
  obtain ⟨l,hl,hb⟩ := minor_bound D P e (amplitudes n) h0 h1 h2 h3
    (fun i => (amplitudes_pos hn i).le) ht
  obtain ⟨hz,hv⟩ := combined hn hR hu h0 h1 h2 h3 hl
  exact finish (k:=250*R) (S:=10000*R) (by omega) (by omega)
    (norm_pos_iff.mpr hne) hz hb hv

theorem minor_log {n R : ℕ} {m : Fin 4 → ℕ} (D P : ℂ[X])
    (e : Fin (250*R) ↪ Fin (250*R+2))
    (hn : 2 ≤ n) (hR : 5000 ≤ R) (hu : log n < 12400*((R:ℝ)+1))
    (h0 : m 0 = 2500*R) (h1 : m 1 = 2500*R) (h2 : m 2 = 2500*R) (h3 : m 3 = 2500*R)
    (ht : ∀ Q : ℂ[X], Q.natDegree ≤ 2*(250*R) → ∃ i : Fin 3, ∃ y : ℝ,
      ‖((Q*P) %ₘ D).coeff (D.natDegree-1)‖ ≤
        ‖lineSample (q i) (r i) (amplitudes n i) pole m y * Q.eval (linePoint (q i) y)‖)
    (hne : ((hankel D P (250*R)).submatrix id e).det ≠ 0) :
    log ‖((hankel D P (250*R)).submatrix id e).det‖ ≤
      -(271410/1000000) * ((250*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ) := by
  have h := minor_log_sharp D P e hn hR hu h0 h1 h2 h3 ht hne
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  norm_num

end Erdos699.Peaks.Eight.FourPoint.FreshArch
