module

public import Erdos699.SevenEntropy
public import Erdos699.SevenStirling

/-!
# A frequency-dependent error for lists of factorials

For each frequency v, we start where v S t is at least one. The
logarithmic remainder for r ≥ t then costs only half a logarithm of
v S r, plus one for the upper estimate.
-/

@[expose] public section
namespace Erdos699.Seven.Analytic.Sharp
open Real

set_option maxHeartbeats 2600000

def err (e : Rated) (h : ℕ) : ℚ :=
  (e.w:ℚ) * ((h:ℚ) + 2 - e.k/65536) / 2

def errSum (P : List Rated) (h : ℕ) : ℚ := (P.map (fun e => err e h)).sum

def ready (e : Rated) (S t : ℕ) : Prop := e.ok ∧ e.b ≤ e.a * (S*t)

instance (e : Rated) (S t : ℕ) : Decidable (ready e S t) := by
  unfold ready; infer_instance

private theorem scaled {v k : ℝ} {S t r h : ℕ}
    (hs : 0 < S) (ht : 0 < t) (hr : t ≤ r) (he : 4*S*t ≤ 2^h)
    (hv : 0 < v) (hmin : 1 ≤ v * ((S:ℝ)*t)) (hi : log v ≤ -k*log 2) :
    1 + log (v * ((S*r:ℕ):ℝ)) / 2 ≤
      ((h:ℝ) + 2 - k) / 2 * ((r:ℝ) * log 2 / t) := by
  have hS : 0 < (S:ℝ) := by exact_mod_cast hs
  have hT : 0 < (t:ℝ) := by exact_mod_cast ht
  have hTR : (t:ℝ) ≤ r := by exact_mod_cast hr
  have hR := hT.trans_le hTR
  have h₂ : 1 ≤ 2*log 2 := by
    have hz := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hz
    linarith only [hz]
  have hbase : 1 + log (v * ((S:ℝ)*t)) ≤ ((h:ℝ)-k)*log 2 := by
    have ha := log_budget S t t h hs ht le_rfl he
    rw [mul_assoc] at ha
    have hz := le_of_mul_le_mul_left ha hT
    rw [log_mul hv.ne' (by positivity)]
    linarith only [hz,hi]
  have hm := log_le_sub_one_of_pos (div_pos hR hT)
  rw [log_div hR.ne' hT.ne'] at hm
  have hmul := (le_div_iff₀ hT).mp (le_sub_iff_add_le.mp hm)
  have hsmall := mul_le_mul_of_nonneg_right hTR (log_nonneg hmin)
  have hbig := mul_le_mul_of_nonneg_left hbase hR.le
  apply le_of_mul_le_mul_right _ hT
  rw [mul_assoc _ (_ / _) _, div_mul_cancel₀ _ hT.ne', Nat.cast_mul]
  simp only [log_mul hv.ne' (by positivity : (S:ℝ)*t ≠ 0),
    log_mul hv.ne' (by positivity : (S:ℝ)*r ≠ 0),log_mul hS.ne' hR.ne',
    log_mul hS.ne' hT.ne'] at hsmall hbig ⊢
  linarith only [hTR,hmul,hsmall,hbig,mul_le_mul_of_nonneg_left h₂ hR.le]

private theorem term_bound {e : Rated} {S t r h : ℕ} (he : ready e S t)
    (hs₀ : 0 < S) (ht : 0 < t) (hr : t ≤ r) (hx₂ : 4*S*t ≤ 2^h) :
    let N := S*r
    (e.slope:ℝ) * (N * log N - N) + e.lo * (N * log 2) -
      err e h * ((r:ℝ) * log 2 / t) ≤ (e.w:ℝ) * log ((e.a*N/e.b).factorial : ℝ) ∧
    (e.w:ℝ) * log ((e.a*N/e.b).factorial : ℝ) ≤
      (e.slope:ℝ) * (N * log N - N) + e.hi * (N * log 2) + err e h * ((r:ℝ) * log 2 / t) := by
  intro N
  obtain ⟨⟨ha,hab,hva,hvb⟩,hmin⟩ := he
  have hb := ha.trans_le hab
  have hn₀ : 0 < N := Nat.mul_pos hs₀ (ht.trans_le hr)
  let v := (e.a:ℝ) / e.b
  have hp : 0 < v := by unfold v; positivity
  have h₀ : 1 ≤ v * ((S:ℝ)*t) := by
    unfold v
    rw [div_mul_eq_mul_div, one_le_div (by positivity)]
    exact_mod_cast hmin
  have h₁ : 1 ≤ v * (N:ℝ) := by
    unfold N
    rw [Nat.cast_mul]
    exact h₀.trans (by gcongr)
  have hx : ⌊v*N⌋₊ = e.a*N/e.b := by
    rw [show v*N = (↑(e.a*N) : ℝ) / (e.b:ℝ) by unfold v; push_cast; ring]
    rw [Nat.floor_div_natCast, Nat.floor_natCast]
  have hc := log_factorial_sharp (v*N) h₁
  rw [hx, log_mul hp.ne' (by positivity : (N:ℝ) ≠ 0)] at hc
  have lo : (-((e.k:ℝ)+1)/65536)*log 2 ≤ log v := by
    have hh : (e.b:ℝ)^65536 ≤ (e.a:ℝ)^65536*2^(e.k+1) := by exact_mod_cast hvb
    have hx := log_le_log (by positivity) hh
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at hx
    push_cast at hx
    rw [show v = (e.a:ℝ) / e.b by rfl, log_div (by positivity) (by positivity)]
    linarith only [hx]
  have hi : log v ≤ (-(e.k:ℝ)/65536)*log 2 := by
    have hh : (e.a:ℝ)^65536*2^e.k ≤ (e.b:ℝ)^65536 := by exact_mod_cast hva
    have hx := log_le_log (by positivity) hh
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at hx
    push_cast at hx
    rw [show v = (e.a:ℝ) / e.b by rfl, log_div (by positivity) (by positivity)]
    linarith only [hx]
  have hs : (e.slope:ℝ) = e.w*v := by simp [Rated.slope,v]
  have hbnd := scaled (k := (e.k:ℝ)/65536) hs₀ ht hr hx₂ hp h₀ (by
    rw [neg_div] at hi
    exact hi)
  change 1 + log (v * (N:ℝ)) / 2 ≤ _ at hbnd
  rw [log_mul hp.ne' (by positivity : (N:ℝ) ≠ 0)] at hbnd
  have ht₁ := mul_le_mul_of_nonneg_left hbnd (by positivity : 0 ≤ (e.w:ℝ))
  unfold Rated.lo Rated.hi err
  simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_sub, Rat.cast_add,
    Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat]
  rw [hs]
  constructor
  · linarith only [ht₁, Nat.cast_nonneg (α := ℝ) e.w,
      mul_le_mul_of_nonneg_left hc.1 (by positivity : 0 ≤ (e.w:ℝ)),
      mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ (e.w:ℝ)*v*N)]
  · linarith only [ht₁,mul_le_mul_of_nonneg_left hc.2 (by positivity : 0 ≤ (e.w:ℝ)),
      mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (e.w:ℝ)*v*N)]

theorem floor_bound {P : List Rated} {S t r h : ℕ} (hP : ∀ e ∈ P, ready e S t)
    (hs₀ : 0 < S) (ht : 0 < t) (hr : t ≤ r) (hx₂ : 4*S*t ≤ 2^h) :
    let N := S*r
    (slopeSum P:ℝ) * (N * log N - N) + lowSum P * (N * log 2) -
      errSum P h * ((r:ℝ) * log 2 / t) ≤ mass N (fun q => (floors (raw P) N q:ℝ)) ∧
    mass N (fun q => (floors (raw P) N q:ℝ)) ≤
      (slopeSum P:ℝ) * (N * log N - N) + highSum P * (N * log 2) +
        errSum P h * ((r:ℝ) * log 2 / t) := by
  intro N
  induction P with
  | nil => simp [raw, floors, slopeSum, lowSum, highSum, errSum, mass_zero]
  | cons e P ih =>
    have he := hP e (by simp)
    obtain ⟨hl,hu⟩ := ih (fun u hu => hP u (by simp [hu]))
    have hv : e.a*N/e.b ≤ N :=
      (Nat.div_le_iff_le_mul_add_pred (he.1.1.trans_le he.1.2.1)).mpr (by
        have hh := Nat.mul_le_mul_right N he.1.2.1
        omega)
    have hM : mass N (fun q => (floors (raw (e::P)) N q:ℝ)) =
        e.w * log ((e.a*N/e.b).factorial:ℝ) + mass N (fun q => (floors (raw P) N q:ℝ)) := by
      simp only [raw,Rated.term,floors,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,← Nat.div_div_eq_div_mul]
      rw [mass_add, mass_mul, mass_fact hv]
    obtain ⟨hl',hu'⟩ := term_bound he hs₀ ht hr hx₂
    rw [hM, show slopeSum (e::P) = e.slope + slopeSum P by rfl,
      show lowSum (e::P) = e.lo + lowSum P by rfl,
      show highSum (e::P) = e.hi + highSum P by rfl,
      show errSum (e::P) h = err e h + errSum P h by rfl]
    simp only [Rat.cast_add]
    constructor <;> linarith only [hl,hu,hl',hu']

end Erdos699.Seven.Analytic.Sharp
