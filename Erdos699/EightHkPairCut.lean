module

public import Erdos699.EightHkPairRank
public import Erdos699.EightHkPairDenominator
public import Erdos699.EightHkPairSample
public import Erdos699.EightFourLocalScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Combining the estimates for three poles

The unused odd point has order zero. The real estimate can use the
same rectangular matrix and line sample as in the four-pole argument.
Only the two active gaps enter the selection of a sample.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Pair
open Real Nine Polynomial FourPoint
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

def ArchBound (m₀ m₁ m₂ m₃ k h r A : ℕ) (q ρ : Fin 3 → ℝ) : Prop :=
  ∀ {n R : ℕ}, 2 ≤ n → r ≤ R → log n < (h:ℝ)*((R:ℝ)+1) →
    ∀ (D P : ℂ[X]) (e : Fin (k*R) ↪ Fin (k*R+2)),
    (∀ Q : ℂ[X], Q.natDegree ≤ 2*(k*R) → ∃ i : Fin 3, ∃ y : ℝ,
      ‖((Q*P) %ₘ D).coeff (D.natDegree-1)‖ ≤
        ‖lineSample (q i) (ρ i) (amplitudes n i) Arch.pole
          ![m₀*R,m₁*R,m₂*R,m₃*R] y * Q.eval (linePoint (q i) y)‖) →
    ((hankel D P (k*R)).submatrix id e).det ≠ 0 →
    log ‖((hankel D P (k*R)).submatrix id e).det‖ ≤
      (A:ℝ)/1000000 * ((k*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ)

private theorem scale_choice {n r h : ℕ} (hn : 2^100000000 ≤ n) (hh : 0 < h)
    (hs : r*h ≤ 69310000) :
    ∃ R : ℕ, r ≤ R ∧ (h:ℝ)*R ≤ log n ∧ log n < (h:ℝ)*((R:ℝ)+1) := by
  have hb : (2:ℝ)^100000000 ≤ n := by
    have he := Nat.cast_le (α:=ℝ) |>.2 hn
    rwa [Nat.cast_pow,Nat.cast_ofNat] at he
  have hl := log_le_log (by positivity) hb
  rw [log_pow, Nat.cast_ofNat] at hl
  have hd : 0 < (h:ℝ) := by positivity
  have hr : (r:ℝ) * h ≤ 69310000 := by exact_mod_cast hs
  have hz : (r:ℝ) ≤ log n / h := by
    rw [le_div_iff₀ hd]
    linarith only [hr,hl,Six2061.log_two_bounds.1]
  let R := ⌊log n / h⌋₊
  have hu : log n / h < (R:ℝ)+1 := Nat.lt_floor_add_one _
  have hv : (R:ℝ) ≤ log n / h := Nat.floor_le ((Nat.cast_nonneg _).trans hz)
  rw [le_div_iff₀ hd,mul_comm] at hv
  rw [div_lt_iff₀ hd,mul_comm] at hu
  exact ⟨R,Nat.le_floor hz,hv,hu⟩

private theorem required {g : Parameters} {R B A C₀ a b d : ℕ} {q : ℚ}
    (hR : 0 < R) (hq : q ≠ 0) (hb : C₀+A ≤ B)
    (hnum : (B:ℝ)/1000000 * ((g.k*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ) ≤ log (q.num.natAbs:ℝ))
    (hreal : log |(q:ℝ)| ≤ (A:ℝ)/1000000 * ((g.k*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ))
    (hden : 1000000000 * log (q.den:ℝ) ≤
      g.factor R * (pairPrice g.even g.three g.seven g.k g.h a b d:ℝ)) :
    C₀*10000000 ≤ pairPrice g.even g.three g.seven g.k g.h a b d := by
  rw [← Local.log_gap hq] at hden
  have h₁ := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).2 hb) (g.factor_pos hR).le
  apply (Nat.cast_le (α:=ℝ)).mp
  apply (mul_le_mul_iff_right₀ (g.factor_pos hR)).mp
  unfold Parameters.factor at hden h₁ ⊢
  push_cast at hnum hreal h₁ ⊢
  linarith only [hnum,hreal,hden,h₁]

theorem price_lower {n : ℕ} {w : Quad} {m₀ m₁ m₂ m₃ k h r A B C₀ : ℕ}
    {q ρ : Fin 3 → ℝ} {t : Fin 3}
    (hrank : PairRank m₀ m₁ m₂ m₃ k r B)
    (harch : ArchBound m₀ m₁ m₂ m₃ k h r A q ρ)
    (hb : C₀+A ≤ B) (hh : 0 < h) (hr : 0 < r) (hs : r*h ≤ 69310000)
    (hk : 0 < k) (hm₀ : k < m₀) (hm₂ : k < m₂)
    (hzero : (t = 1 ∧ m₃ = 0) ∨ (t = 2 ∧ m₁ = 0))
    (hrpos : ∀ i, 0 < ρ i) (hne : ∀ (i : Fin 3) (j : Fin 4), q i ≠ Arch.pole j)
    (hsign : ∀ i : Fin 3, i ≠ 2 → ∀ j : Fin 4,
      Vertical.side (q i-Arch.pole j) = Vertical.side (Arch.q (![0,t,0] i)-Arch.pole j))
    (hin : JointSlots.Input n w) :
    C₀*10000000 ≤ pairPrice (m₀+m₂) (if m₃ = 0 then 0 else m₀+m₃)
      (if m₁ = 0 then 0 else m₀+m₁) k h (levels n).a (levels n).b (levels n).d := by
  obtain ⟨R,hR,hl,hu⟩ := scale_choice hin.large hh hs
  have hR₀ := lt_of_lt_of_le hr hR
  let m : Fin 4 → ℕ := ![m₀*R,m₁*R,m₂*R,m₃*R]
  let g : Parameters := ⟨m₀+m₂,k,if m₃ = 0 then 0 else m₀+m₃,
    if m₁ = 0 then 0 else m₀+m₁,k,h,hk,le_rfl⟩
  have h₀ : k*R < m 0 := Nat.mul_lt_mul_of_pos_right hm₀ hR₀
  have h₂ : k*R < m 2 := Nat.mul_lt_mul_of_pos_right hm₂ hR₀
  have hm := Nat.zero_lt_of_lt h₀
  have hz : (t = 1 ∧ m 3 = 0) ∨ (t = 2 ∧ m 1 = 0) := by
    simpa [m,hR₀.ne'] using hzero
  have hodd : m 1 = 0 ∨ m 3 = 0 := hz.elim (fun v => Or.inr v.2) (fun v => Or.inl v.2)
  obtain ⟨P,hp⟩ := some_target n w m
  obtain ⟨e,hq,hsupp,hprod⟩ := good_places_active hin h₀ h₂ hp
  have hnum := hrank (R:=R) hR (Int.natAbs_pos.mpr (fun h => hq (Rat.num_eq_zero.mp h))) hprod
  have hdeg : 2*(k*R)+1 < ∑ i, m i := by
    rw [Fin.sum_univ_four]
    omega
  let D := denominator (fun i => (Arch.pole i:ℂ)) m
  have hdet : ((hankel D (P.map (Rat.castHom ℂ)) (k*R)).submatrix id e).det ≠ 0 := by
    unfold D
    rw [complex_minor]
    exact_mod_cast hq
  have hc := Hk.complex_contact (m:=m) hp
  have ht := sample_active hin hrpos hne hsign hm hz hdeg hc
  have he := harch ((by decide : 2 ≤ 14).trans hin.hn14) hR hu D (P.map (Rat.castHom ℂ)) e ht hdet
  unfold D at he
  rw [complex_minor_norm] at he
  have hu₃ : (if m 3 = 0 then 0 else m 0 + m 3) = g.three*R := by
    by_cases h : m₃ = 0 <;> simp [m,g,h,hR₀.ne',add_mul]
  have hu₁ : (if m 1 = 0 then 0 else m 0 + m 1) = g.seven*R := by
    by_cases h : m₁ = 0 <;> simp [m,g,h,hR₀.ne',add_mul]
  have hu₂ : m 0 + m 2 = g.even*R := by simp [m,g,add_mul]
  have hd := denominator_price (g:=g) (R:=R) (col:=e) hin hl hR₀ hm hu₂ hodd hu₃ hu₁ hp hq hsupp
  exact required (g:=g) (R:=R) hR₀ hq hb hnum he hd

end Erdos699.Peaks.Eight.Hk.Pair
