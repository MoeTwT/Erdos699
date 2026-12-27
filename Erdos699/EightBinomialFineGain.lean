module

public import Erdos699.EightEarlyAPTrimDivide
import all Erdos699.EightEarlyAPPack
import all Erdos699.EightEarlyAPTrimDivide

/-!
# A reduced bound for the cost of discarded prime powers

The last occurrence of each prime is accounted for separately. If N ≤ U²
and N ≤ V³, every preceding occurrence is covered by the product of the
least common multiple through U and two copies of the one through V.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval.Fine
open Erdos699.Seven.Four Erdos699.Seven.Analytic Real Finset
set_option Elab.async false
set_option maxHeartbeats 2600000

def Bound (x y z G : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ 2*(x+y+z) ≤ 360 ∧ 0 < G ∧
  ∃ L : ℕ, 2*G^10 ≤ L^10 ∧ ∀ r : ℕ, 150000 ≤ r →
    1 + log ((2*(x+y+z)*r:ℕ):ℝ) + r * log L ≤
      log (pack (2*(x+y+z)*r) (shifted (x*r) (y*r) (z*r)))

private theorem log_layers {p N u v : ℕ} (hp : p.Prime) (hN : 0 < N)
    (hu : N ≤ u^2) (hv : N ≤ v^3) :
    Nat.log p N ≤ Nat.log p u + 2*Nat.log p v + 1 := by
  have h (a b : ℕ) (h : N ≤ a^b) (hb : 0 < b) :
      Nat.log p N < (Nat.log p a + 1)*b := by
    apply Nat.log_lt_of_lt_pow hN.ne'
    rw [pow_mul]
    exact h.trans_lt (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self hp.one_lt a) hb.ne')
  have h1 := h u 2 hu (by decide)
  have h2 := h v 3 hv (by decide)
  omega

private def cost (u v : ℕ) := Nat.lcmUpto 180 * Nat.lcmUpto u * (Nat.lcmUpto v)^2

private theorem cost_pos (u v : ℕ) : 0 < cost u v := by
  unfold cost
  exact Nat.mul_pos (Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.lcmUpto_pos _))
    (Nat.pow_pos (Nat.lcmUpto_pos _))

private theorem all_dvd {N u v y a z : ℕ} {f : ℕ → ℕ} (hN : 0 < N) (hu : N ≤ u^2)
    (hv : N ≤ v^3) (hy : 0 < y) (hz : 0 < z) (ha : a ∣ z)
    (hsmall : ∀ p : ℕ, p.Prime → 180 < p → ¬p ∣ a)
    (hF : ∀ q : ℕ, f q ≤ if q ≤ N then 1 else 0)
    (hlarge : ∀ p e : ℕ, p.Prime → 180 < p → 0 < e → f (p^e) = 1 → ¬p^e ∣ y → p ∣ z) :
    pack N f * a ∣ cost u v * y * z := by
  have hA : a ≠ 0 := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos ha hz)
  have hc := (cost_pos u v).ne'
  have hK := (pack_pos N f).ne'
  apply (Nat.factorization_prime_le_iff_dvd (mul_ne_zero hK hA)
    (mul_ne_zero (mul_ne_zero hc hy.ne') hz.ne')).mp
  intro p hp
  rw [Nat.factorization_mul hK hA,Nat.factorization_mul (mul_ne_zero hc hy.ne') hz.ne',
    Nat.factorization_mul hc hy.ne']
  have hv0 := Nat.lcmUpto_ne_zero v
  have hu0 := Nat.lcmUpto_ne_zero u
  have h180 := Nat.lcmUpto_ne_zero 180
  rw [cost,Nat.factorization_mul (mul_ne_zero h180 hu0) (pow_ne_zero _ hv0),
    Nat.factorization_mul h180 hu0,Nat.factorization_pow]
  simp only [add_apply,smul_eq_mul,smul_apply,Nat.factorization_lcmUpto _ hp]
  have hx := cut (f:=f) hp hN le_rfl (fun i _ => hF (p^i))
  have hl := log_layers hp hN hu hv
  have hz' := (Nat.factorization_prime_le_iff_dvd hA hz.ne').mpr ha p hp
  rcases le_or_gt p 180 with h|h
  · have hh : 1 ≤ Nat.log p 180 := (Nat.le_log_iff_pow_le hp.one_lt (by decide : 180 ≠ 0)).mpr
      (by simpa using h)
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd (hsmall p hp h)]
  by_cases hd : p ∣ y*z
  · have hyz := (hp.dvd_iff_one_le_factorization (mul_ne_zero hy.ne' hz.ne')).mp hd
    rw [Nat.factorization_mul hy.ne' hz.ne',add_apply] at hyz
    omega
  have hq : (pack N f).factorization p ≤ Nat.log p 1 := by
    apply cut hp (by decide) hN
    intro e he
    have hf := hF (p^e)
    split
    · split at hf <;> omega
    · by_contra! hh
      have hi : f (p^e) = 1 := by split at hf <;> omega
      have hn' : ¬ p^e ∣ y :=
        fun h' => hd (dvd_mul_of_dvd_left ((dvd_pow_self p he.ne').trans h') _)
      exact hd (dvd_mul_of_dvd_right (hlarge p e hp h he hi hn') _)
  rw [Nat.log_one_right] at hq
  omega

private theorem comparison {G L : ℕ} (hG : 0 < G) (hl : 2*G^10 ≤ L^10) :
    log 2 + 10*log (G:ℝ) ≤ 10*log L := by
  have h := log_le_log (by positivity : (0:ℝ) < 2*(G:ℝ)^10)
    (show 2*(G:ℝ)^10 ≤ (L:ℝ)^10 by exact_mod_cast hl)
  rw [log_mul (by norm_num) (by positivity),log_pow,log_pow] at h
  norm_num at h
  exact h

private theorem gain {x y z G r : ℕ} (hb : Bound x y z G) (hr : 150000 ≤ r) :
    cost (r/20+1) (r/360+1) * (x*r+1) * G^r ≤
      pack (2*(x+y+z)*r) (shifted (x*r) (y*r) (z*r)) := by
  obtain ⟨hx,hy,hz,hS,hG,L,hL,hb⟩ := hb
  let S := 2*(x+y+z)
  have hs : 0 < S := by unfold S;omega
  have hr0 : 0 < r := by omega
  have hv : x*r+1 ≤ S*r := Nat.mul_lt_mul_of_pos_right (by unfold S;omega : x < S) hr0
  have hlog := log_budget S 150000 r 28 hs (by decide) hr (by unfold S;omega)
  have hc := Cheb39.lcm_sharp 180
  have hc1 := Cheb39.lcm_sharp (r/20+1)
  have hc2 := Cheb39.lcm_sharp (r/360+1)
  have hstep : 1000*(180 + ((r/20+1:ℕ):ℝ) + 2*((r/360+1:ℕ):ℝ)) ≤ 58*(r:ℝ) := by
    exact_mod_cast (show 1000*(180 + (r/20+1) + 2*(r/360+1)) ≤ 58*r by omega)
  have hstep' := mul_le_mul_of_nonneg_right hstep (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have hu := log_le_log (show 0 < ((x*r+1:ℕ):ℝ) by positivity)
    (show ((x*r+1:ℕ):ℝ) ≤ ((S*r:ℕ):ℝ) by exact_mod_cast hv)
  have hg := hb r hr
  have hd := mul_le_mul_of_nonneg_left (comparison hG hL) (Nat.cast_nonneg (α:=ℝ) r)
  have hp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  apply (Nat.cast_le (α:=ℝ)).mp
  apply (log_le_log_iff (by exact_mod_cast Nat.mul_pos (Nat.mul_pos (cost_pos _ _) (Nat.succ_pos _)) (Nat.pow_pos hG)) (by exact_mod_cast pack_pos _ _)).mp
  have ha : (0:ℝ) < Nat.lcmUpto 180 := by exact_mod_cast Nat.lcmUpto_pos _
  have ha1 : (0:ℝ) < Nat.lcmUpto (r/20+1) := by exact_mod_cast Nat.lcmUpto_pos _
  have ha2 : (0:ℝ) < Nat.lcmUpto (r/360+1) := by exact_mod_cast Nat.lcmUpto_pos _
  rw [cost,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul ha.ne' ha1.ne',log_pow,log_pow]
  unfold S at *
  norm_num only [Cheb39.rate,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,Rat.cast_div,
    Rat.cast_ofNat] at hc hc1 hc2 hlog hg hu hstep' ⊢
  linarith only [hc,hc1,hc2,hlog,hg,hu,hd,hp,hstep']

end Erdos699.Peaks.Eight.AP.Interval.Fine
