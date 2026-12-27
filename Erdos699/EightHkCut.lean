module

public import Erdos699.EightHkDenominator
public import Erdos699.EightHkSample
public import Erdos699.EightFreshArchMinor
public import Erdos699.EightFourLocalScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Combining the numerator, denominator and real estimates

The same rational determinant enters all three inequalities. A rank
bound measured in millionths gives a test on the three lower exponents
without restricting the arrangement of the four primes.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk
open Real Nine Polynomial FourPoint
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

theorem choose_scale {n : ℕ} (hn : 2^100000000 ≤ n) :
    ∃ R : ℕ, 5000 ≤ R ∧ 12400*(R:ℝ) ≤ log n ∧ log n < 12400*((R:ℝ)+1) := by
  have hb : (2:ℝ)^100000000 ≤ n := by
    have he := Nat.cast_le (α:=ℝ) |>.2 hn
    rwa [Nat.cast_pow, Nat.cast_ofNat] at he
  have hl := log_le_log (by positivity) hb
  rw [log_pow, Nat.cast_ofNat] at hl
  have h₀ : 5000 ≤ log n / 12400 := by linarith only [hl,Six2061.log_two_bounds.1]
  let R := ⌊log n / 12400⌋₊
  have hu : log n / 12400 < (R:ℝ)+1 := Nat.lt_floor_add_one _
  have hd : (R:ℝ) ≤ log n / 12400 := Nat.floor_le (by linarith only [h₀])
  have hR : (5000:ℝ) ≤ R := by
    by_contra! h
    have : R < 5000 := by exact_mod_cast h
    have ht : (R:ℝ)+1 ≤ 5000 := by exact_mod_cast (show R+1 ≤ 5000 by omega)
    exact (not_lt_of_ge h₀) (hu.trans_le ht)
  exact ⟨R,by exact_mod_cast hR,by linarith only [hd],by linarith only [hu]⟩

/-- Compare the three logarithmic estimates on a single rational minor. -/
theorem Parameters.required {g : Parameters} {R B D a b d : ℕ} {q : ℚ}
    (hR : 0 < R) (hq : q ≠ 0)
    (hnum : (B:ℝ)/1000000 * ((g.k*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ) ≤ Real.log (q.num.natAbs:ℝ))
    (hreal : Real.log |(q:ℝ)| ≤ -((D:ℝ)/1000000) * ((g.k*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ))
    (hden : 1000000000 * Real.log (q.den:ℝ) ≤ g.factor R * (g.price a b d:ℝ)) :
    (B+D)*10000000 ≤ g.price a b d := by
  rw [← Local.log_gap hq] at hden
  apply (Nat.cast_le (α:=ℝ)).mp
  apply (mul_le_mul_iff_right₀ (g.factor_pos hR)).mp
  unfold factor at hden ⊢
  push_cast at hnum hreal ⊢
  linarith only [hnum,hreal,hden]

private theorem lines_ne (i : Fin 3) (j : Fin 4) : FreshArch.q i ≠ Arch.pole j := by
  fin_cases i <;> fin_cases j <;> norm_num [FreshArch.q,Arch.pole]

private theorem lines_side (i : Fin 3) (j : Fin 4) :
    Vertical.side (FreshArch.q i - Arch.pole j) = Vertical.side (Arch.q i - Arch.pole j) := by
  fin_cases i <;> fin_cases j <;> norm_num [Vertical.side,FreshArch.q,Arch.q,Arch.pole]

private theorem upper {n R : ℕ} {w : Quad} {P : ℚ[X]}
    (hin : JointSlots.Input n w) (hR : 5000 ≤ R) (hu : log n < 12400*((R:ℝ)+1))
    (hp : ∀ i, (X-C (poles i))^(2500*R) ∣ P-C (target n w i))
    (e : Fin (250*R) ↪ Fin (250*R+2))
    (hq : ((hankel (denominator poles (fun _ => 2500*R)) P (250*R)).submatrix id e).det ≠ 0) :
    log |(((hankel (denominator poles (fun _ => 2500*R)) P (250*R)).submatrix id e).det:ℝ)| ≤
      -(271590/1000000) * ((250*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ) := by
  let m : Fin 4 → ℕ := fun _ => 2500*R
  have hn : 2 ≤ n := (by decide : 2 ≤ 14).trans hin.hn14
  have hm : ∀ i, 0 < m i := fun _ => by dsimp [m];omega
  have hdeg : 2*(250*R)+1 < ∑ i, m i := by rw [Fin.sum_univ_four];dsimp [m];omega
  let D := denominator (fun i => (Arch.pole i:ℂ)) m
  have hne : ((hankel D (P.map (Rat.castHom ℂ)) (250*R)).submatrix id e).det ≠ 0 := by
    unfold D
    rw [complex_minor]
    exact_mod_cast hq
  have hc := Hk.complex_contact (m:=m) hp
  have ht := sample hin FreshArch.line_r_pos lines_ne lines_side hm hdeg hc
  have hb := FreshArch.minor_log_sharp (m:=m) D (P.map (Rat.castHom ℂ)) e hn hR hu
    rfl rfl rfl rfl ht hne
  unfold D at hb
  rw [complex_minor_norm] at hb
  exact hb

/-- A necessary condition for any arrangement of the four prime powers. -/
theorem price_lower_sharp {B n : ℕ} {w : Quad} (hrank : RankBound B) (hin : JointSlots.Input n w) :
    (B+271590)*10000000 ≤ price (levels n).a (levels n).b (levels n).d := by
  obtain ⟨R,hR,hl,hu⟩ := choose_scale hin.large
  let m : Fin 4 → ℕ := fun _ => 2500*R
  have hm : ∀ i, 250*R < m i := fun _ => by dsimp [m];omega
  have hm0 : ∀ i, 0 < m i := fun i => Nat.zero_lt_of_lt (hm i)
  obtain ⟨P,_,hp⟩ := interpolant poles_injective (target n w) m hm0
  obtain ⟨e,hq,hs,hprod⟩ := good_places hin hm hp
  have hn := hrank (R:=R) hR (Int.natAbs_pos.mpr (fun h => hq (Rat.num_eq_zero.mp h))) hprod
  have he := upper hin hR hu hp e hq
  have hlog : equal.h*(R:ℝ) ≤ log n := by simpa [equal] using hl
  have hw : 2500*R + 2500*R = 5000*R := by omega
  have hd := Parameters.denominator_price (g:=equal) (R:=R) (col:=e) hin hlog
    (by omega) hm0 hw hw hw hw hp hq hs
  apply Parameters.required (g:=equal) (B:=B) (D:=271590) (R:=R)
    (by omega) hq hn _ hd
  simpa only [Nat.cast_ofNat,m,equal] using he

theorem price_lower {B n : ℕ} {w : Quad} (hrank : RankBound B) (hin : JointSlots.Input n w) :
    (B+271410)*10000000 ≤ price (levels n).a (levels n).b (levels n).d :=
  le_trans (by omega) (price_lower_sharp hrank hin)

theorem corner_valid {B n : ℕ} {w v : Quad} (hrank : RankBound B) (hin : JointSlots.Input n w)
    (hv : price v.a v.b v.d < (B+271590)*10000000) : (Six2061.cornerRow v).holds (levels n) :=
  corner_valid_of_price (price_lower_sharp hrank hin) hv

theorem corners_valid {B n : ℕ} {w : Quad} {vs : List Quad}
    (hrank : RankBound B) (hin : JointSlots.Input n w)
    (hv : vs.all (fun v => decide (price v.a v.b v.d < (B+271590)*10000000)) = true) :
    ProductTree.Valid (vs.map Six2061.cornerRow) (levels n) :=
  corners_valid_of_price (price_lower_sharp hrank hin) hv

end Erdos699.Peaks.Eight.Hk
