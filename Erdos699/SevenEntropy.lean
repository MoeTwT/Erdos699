module

public import Erdos699.SevenFloorTerms
public import Erdos699.SevenMassLCM
public import Erdos699.SevenLogFactorial
public import Erdos699.SevenPowBits

/-!
# Evaluating signed factorial estimates by rational arithmetic

Compare powers for a dyadic enclosure of each log ratio. A
balanced list cancels the main term N log N - N, leaving only the
frequency terms, the cutoff costs and the logarithmic rounding losses.
-/

@[expose] public section
namespace Erdos699.Seven.Analytic
open Real

set_option maxHeartbeats 1400000
set_option exponentiation.threshold 300000000

def high (a : ℕ) : ℚ := (Bits.hi a : ℚ) / (2:ℚ)^28

theorem upper_log {a : ℕ} (ha : 0 < a) : log a ≤ (high a : ℝ)*log 2 := by
  have h₁ : (a:ℝ)^((2:ℕ)^28) ≤ (2:ℝ)^(Bits.hi a) := by exact_mod_cast Bits.upper a
  have h₂ := log_le_log (by positivity) h₁
  rw [log_pow, log_pow] at h₂
  unfold high
  push_cast at h₂ ⊢
  norm_num1 at h₂ ⊢
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact h₂

structure Rated where
  a : ℕ
  b : ℕ
  w : ℕ
  k : ℕ

def Rated.term (e : Rated) : Term := ⟨e.a,e.b,e.w⟩
def raw (P : List Rated) : List Term := P.map Rated.term

def Rated.slope (e : Rated) : ℚ := (e.w : ℚ) * (e.a / (e.b : ℚ))
def Rated.lo (e : Rated) : ℚ := e.slope * (-((e.k:ℚ)+1)/65536)
def Rated.hi (e : Rated) : ℚ := e.slope * (-(e.k:ℚ)/65536)
def Rated.ok (e : Rated) : Prop :=
  0 < e.a ∧ e.a ≤ e.b ∧ e.a^65536*2^e.k ≤ e.b^65536 ∧ e.b^65536 ≤ e.a^65536*2^(e.k+1)

instance (e : Rated) : Decidable e.ok := by unfold Rated.ok; infer_instance

private theorem term_bound {e : Rated} (he : e.ok) {N : ℕ} (hn : 1 ≤ N) :
    (e.slope:ℝ) * (N * log N - N) + e.lo * (N * log 2) - e.w * (1 + log N) ≤
      (e.w:ℝ) * log ((e.a*N/e.b).factorial : ℝ) ∧
    (e.w:ℝ) * log ((e.a*N/e.b).factorial : ℝ) ≤
      (e.slope:ℝ) * (N * log N - N) + e.hi * (N * log 2) + e.w * (1 + log N) := by
  obtain ⟨ha,hab,hva,hvb⟩ := he
  have hb := ha.trans_le hab
  have hn₀ : 0 < N := hn
  let v := (e.a:ℝ) / e.b
  have hp : 0 < v := by unfold v; positivity
  have hn' : (v * N : ℝ) ≤ N :=
    mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hab))
  have hx : ⌊v*N⌋₊ = e.a*N/e.b := by
    rw [show v*N = (↑(e.a*N) : ℝ) / (e.b:ℝ) by unfold v; push_cast; ring]
    rw [Nat.floor_div_natCast, Nat.floor_natCast]
  have h := abs_le.mp (log_factorial N (v*N) (by positivity) hn' hn)
  rw [hx, log_mul hp.ne' (by positivity : (N:ℝ) ≠ 0)] at h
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
  unfold Rated.lo Rated.hi
  push_cast
  rw [hs]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h.1 (by positivity : 0 ≤ (e.w:ℝ)),
      mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ (e.w:ℝ)*v*N)]
  · linarith only [mul_le_mul_of_nonneg_left h.2 (by positivity : 0 ≤ (e.w:ℝ)),
      mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (e.w:ℝ)*v*N)]

def slopeSum (P : List Rated) : ℚ := (P.map Rated.slope).sum
def lowSum (P : List Rated) : ℚ := (P.map Rated.lo).sum
def highSum (P : List Rated) : ℚ := (P.map Rated.hi).sum
def weight (P : List Rated) : ℕ := (P.map Rated.w).sum
def charge (C : List Tail) : ℚ := (C.map fun u => 2*(u.w:ℚ)/u.c).sum

theorem floor_bound {P : List Rated} (hP : ∀ e ∈ P, e.ok) {N : ℕ} (hn : 1 ≤ N) :
    (slopeSum P:ℝ) * (N * log N - N) + lowSum P * (N * log 2) -
      weight P * (1 + log N) ≤ mass N (fun q => (floors (raw P) N q:ℝ)) ∧
    mass N (fun q => (floors (raw P) N q:ℝ)) ≤
      (slopeSum P:ℝ) * (N * log N - N) + highSum P * (N * log 2) +
        weight P * (1 + log N) := by
  induction P with
  | nil => simp [raw, floors, slopeSum, lowSum, highSum, weight, mass_zero]
  | cons e P ih =>
    have he := hP e (by simp)
    obtain ⟨hl,hu⟩ := ih (fun u hu => hP u (by simp [hu]))
    have hv : e.a*N/e.b ≤ N :=
      (Nat.div_le_iff_le_mul_add_pred (he.1.trans_le he.2.1)).mpr (by
        have hh := Nat.mul_le_mul_right N he.2.1
        omega)
    have hM : mass N (fun q => (floors (raw (e::P)) N q:ℝ)) =
        e.w * log ((e.a*N/e.b).factorial:ℝ) + mass N (fun q => (floors (raw P) N q:ℝ)) := by
      simp only [raw,Rated.term,floors,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,← Nat.div_div_eq_div_mul]
      rw [mass_add, mass_mul, mass_fact hv]
    obtain ⟨hl',hu'⟩ := term_bound he hn
    rw [hM, show slopeSum (e::P) = e.slope + slopeSum P by rfl,
      show lowSum (e::P) = e.lo + lowSum P by rfl,
      show highSum (e::P) = e.hi + highSum P by rfl,
      show weight (e::P) = e.w + weight P by rfl]
    push_cast
    constructor <;> linarith only [hl,hu,hl',hu']

theorem tail_bound {C : List Tail} (hC : ∀ e ∈ C, 0 < e.c) (N : ℕ) :
    mass N (fun q => (costs C N q:ℝ)) ≤ charge C * (N * log 2) := by
  induction C with
  | nil => simp [costs,charge,mass_zero]
  | cons e C ih =>
    have hc := hC e (by simp)
    have h := ih (fun u hu => hC u (by simp [hu]))
    have hf (q : ℕ) : (costs (e::C) N q:ℝ) =
        e.w*(if q ≤ N/e.c then 1 else 0 : ℝ) + costs C N q := by
      simp [costs, Nat.le_div_iff_mul_le hc, mul_comm q e.c]
    simp only [hf]
    rw [mass_add, mass_mul, show charge (e::C) = 2*(e.w:ℚ)/e.c + charge C by rfl]
    push_cast
    rw [add_mul]
    apply add_le_add _ h
    apply le_trans (mul_le_mul_of_nonneg_left (cut_cost (Nat.div_le_self N e.c)) (by positivity :
      (0:ℝ) ≤ e.w))
    have hu : ((N/e.c:ℕ):ℝ) ≤ N/(e.c:ℝ) :=
      (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self N e.c)
    calc
      _ ≤ (e.w:ℝ) * (2 * (N/(e.c:ℝ)) * log 2) := by
        have h2 := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
        gcongr
      _ = _ := by ring

end Erdos699.Seven.Analytic
