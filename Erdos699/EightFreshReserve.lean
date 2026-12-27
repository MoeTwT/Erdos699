module

public import Erdos699.EightFourRealSelect
import all Erdos699.EightFourRealSeparated
import all Erdos699.EightFourRealMajorant
import all Erdos699.EightFourRealSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pole factors reserved for the alternants

The radius for separating two vertical lines can exceed the decay
radius on a single line. At each line we reserve two factors per
row of the minor from one particular pole. The remaining factors
control the single-line kernel through logarithmic concavity.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Reserve
open Matrix Finset Polynomial

set_option maxHeartbeats 2300000
set_option Elab.async false

def Available (q r s : ℝ) (t : Fin 4 → ℝ) (m : Fin 4 → ℕ) (L k : ℕ) : Prop :=
  ∃ j : Fin 4, s = |q-t j| ∧ 2*k ≤ m j ∧
    2*(L:ℝ) + 2*(k:ℝ)*(r/(q-t j))^2 ≤ ∑ i, (m i:ℝ)*(r/(q-t i))^2

theorem denominator (q y r s : ℝ) (t : Fin 4 → ℝ) (m : Fin 4 → ℕ) (L k : ℕ)
    (hr : 0 < r) (hd : ∀ i, r ≤ |q-t i|) (hL : Available q r s t m L k) :
    (Real.exp (poleRate q t m) * (1+(y/r)^2)^L) * (1+(y/s)^2)^k ≤
      ‖∏ i, (linePoint q y - (t i : ℂ)) ^ m i‖ := by
  obtain ⟨j,hs,hk,hx⟩ := hL
  have hs0 : 0 < s := hs.symm ▸ hr.trans_le (hd j)
  let m' (i : Fin 4) := m i - if i=j then 2*k else 0
  have hm (i : Fin 4) : m i = m' i + if i=j then 2*k else 0 := by
    unfold m'
    rw [Nat.sub_add_cancel]
    split
    · subst i
      exact hk
    · exact Nat.zero_le _
  have splitSum (f : Fin 4 → ℝ) :
      (∑ i, (m i:ℝ)*f i) = (∑ i, (m' i:ℝ)*f i) + ((2*k:ℕ):ℝ)*f j := by
    calc
      _ = ∑ i, (((m' i + if i=j then 2*k else 0 : ℕ):ℝ) * f i) :=
        sum_congr rfl (fun i _ => by rw [← hm i])
      _ = _ := by simp [add_mul, sum_add_distrib, ite_mul]
  have hd' : 2*(L:ℝ) ≤ ∑ i, (m' i:ℝ)*(r/(q-t i))^2 := by
    rw [splitSum (fun i => (r/(q-t i))^2)] at hx
    push_cast at hx
    linarith only [hx]
  have h₁ := line_denominator q y r t m' L hr hd hd'
  have hp : poleRate q t m = poleRate q t m' + ((2*k:ℕ):ℝ)*Real.log s := by
    rw [hs]
    exact splitSum (fun i => Real.log |q-t i|)
  let U (i : Fin 4) := linePoint q y - (t i:ℂ)
  have ha : (∏ i, U i ^ m i) = (∏ i, U i ^ m' i) * U j ^ (2*k) := by
    calc
      _ = ∏ i, U i ^ (m' i + if i=j then 2*k else 0) :=
        prod_congr rfl (fun i _ => by rw [← hm i])
      _ = _ := by
        simp only [pow_add,prod_mul_distrib]
        congr 1
        rw [prod_eq_single j]
        · rw [ite_eq_left rfl]
        · intro i _ hi
          rw [ite_eq_right hi,pow_zero]
        · simp
  have hu : s^2 * (1+(y/s)^2) = ‖U j‖^2 := by
    have he := line_distance q (t j) y 0
    rw [show linePoint (t j) 0 = (t j:ℂ) by simp [linePoint], sub_zero] at he
    rw [mul_add,mul_one,← mul_pow,mul_div_cancel₀ _ hs0.ne',hs,sq_abs]
    exact he.symm
  change _ ≤ ‖∏ i, U i ^ m i‖
  rw [ha, norm_mul, norm_pow, hp, Real.exp_add, Real.exp_natCast_mul, Real.exp_log hs0,
    pow_mul, pow_mul, ← hu, mul_pow]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₁
    (show (0:ℝ) ≤ (s^2)^k * (1+(y/s)^2)^k by positivity))
  ring

variable {k : ℕ}

theorem line_kernel_bound {k : ℕ} (e : Fin k ↪ Fin (k+2)) (q y r s : Fin k → ℝ)
    (t : Fin 4 → ℝ) (m : Fin 4 → ℕ) (L : Fin k → ℕ)
    (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
    (hb : ∀ i, (1+q i)^2 + (s i)^2 ≤ 121)
    (hg : ∀ i j, q i ≠ q j → (s i)^2 + (s j)^2 ≤ (q i - q j)^2)
    (hd : ∀ i a, r i ≤ |q i - t a|)
    (hL : ∀ i, Available (q i) (r i) (s i) t m (L i) k) :
    let x := fun i => linePoint (q i) (y i)
    ‖(vandermonde x).det * (Matrix.of fun i j => x i ^ (e j).val).det /
        (∏ i, ∏ a, (x i - (t a : ℂ)) ^ m a)‖ ≤
      (2 * 121 ^ k * (∏ i, ∏ j ∈ Ioi i,
        if q j = q i then (y j - y i)^2 else (q j - q i)^2)) /
      (∏ i, Real.exp (poleRate (q i) t m) * (1 + (y i / r i)^2) ^ L i) := by
  let w := fun i => 1 + (y i / s i)^2
  let F := fun i => Real.exp (poleRate (q i) t m) * (1 + (y i / r i)^2) ^ L i
  intro x
  let B := ∏ i, ∏ j ∈ Ioi i,
    if q j = q i then (y j - y i)^2 else (q j - q i)^2
  have hw (i) : 0 < w i := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
  have hF (i) : 0 < F i := mul_pos (Real.exp_pos _) (pow_pos
    (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)) _)
  have hW : 0 < ∏ i, w i ^ k := prod_pos (fun i _ => pow_pos (hw i) _)
  have hD : (∏ i, F i) * (∏ i, w i ^ k) ≤ ‖∏ i, ∏ a, (x i - (t a : ℂ)) ^ m a‖ := by
    rw [norm_prod, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => (mul_pos (hF i) (pow_pos (hw i) _)).le) (fun i _ => ?_)
    exact denominator (q i) (y i) (r i) (s i) t m (L i) k (hr i) (hd i) (hL i)
  have hN := norm_line_alternants e q y s hq (fun i => (hs i).ne') hb hg
  change ‖(vandermonde x).det * (Matrix.of fun i j => x i ^ (e j).val).det‖ ≤
    2 * 121 ^ k * (∏ i, w i ^ k) * B at hN
  rw [mul_right_comm (2 * 121 ^ k)] at hN
  rw [norm_div]
  refine (div_le_div₀ ((norm_nonneg _).trans hN) hN
    (mul_pos (prod_pos (fun i _ => hF i)) hW) hD).trans_eq ?_
  exact mul_div_mul_right _ _ hW.ne'

theorem separated_kernel {e : Fin k ↪ Fin (k+2)} (a : Fin k → Fin 3) (q r s ρ : Fin 3 → ℝ)
    (y : Fin k → ℝ) (t : Fin 4 → ℝ) (m : Fin 4 → ℕ) (L : Fin 3 → ℕ)
    (hinj : Function.Injective q) (hρ : ∀ c d, c ≠ d → (q d - q c)^2 = ρ c * ρ d)
    (hq : ∀ c, 0 ≤ q c) (hr : ∀ c, 0 < r c) (hs : ∀ c, 0 < s c)
    (hb : ∀ c, (1+q c)^2 + (s c)^2 ≤ 121)
    (hg : ∀ c d, c ≠ d → (s c)^2 + (s d)^2 ≤ (q c - q d)^2)
    (hd : ∀ c u, r c ≤ |q c - t u|)
    (hL : ∀ c, Available (q c) (r c) (s c) t m (L c) k) :
    let x := fun i => linePoint (q (a i)) (y i)
    ‖(vandermonde x).det * (Matrix.of fun i j => x i ^ (e j).val).det /
        (∏ i, ∏ u, (x i - (t u : ℂ)) ^ m u)‖ ≤
      2 * 121 ^ k * ∏ c, linePrice (q c) (ρ c) t m k (lineGroup a c).card *
        lineKernel (r c) (L c) (groupHeights a y c) := by
  refine (line_kernel_bound e (fun i => q (a i)) y (fun i => r (a i)) (fun i => s (a i)) t m (fun i => L (a i))
    (fun i => hq _) (fun i => hr _) (fun i => hs _) (fun i => hb _)
    (fun i j h => hg (a i) (a j) (fun he => h (congrArg q he)))
    (fun i => hd _) (fun i => hL _)).trans_eq ?_
  rw [line_pair_grouping a q ρ y hinj hρ, grouped_denominator, mul_div_assoc, ← prod_div_distrib]
  congr 1
  refine prod_congr rfl (fun c _ => ?_)
  rw [linePrice, lineKernel, div_mul_div_comm, mul_comm ((_ : ℝ) ^ 2)]

theorem line_majorant (e : Fin k ↪ Fin (k+2)) (a : Fin k → Fin 3) (q r s ρ : Fin 3 → ℝ)
    (y : Fin k → ℝ) (t : Fin 4 → ℝ) (m : Fin 4 → ℕ) (L : Fin 3 → ℕ)
    (hinj : Function.Injective q) (hρ : ∀ c d, c ≠ d → (q d - q c)^2 = ρ c * ρ d)
    (hp : ∀ c, 0 ≤ ρ c) (hq : ∀ c, 0 ≤ q c) (hr : ∀ c, 0 < r c) (hs : ∀ c, 0 < s c)
    (hb : ∀ c, (1+q c)^2 + (s c)^2 ≤ 121)
    (hg : ∀ c d, c ≠ d → (s c)^2 + (s d)^2 ≤ (q c - q d)^2)
    (hd : ∀ c u, r c ≤ |q c - t u|)
    (hL : ∀ c, Available (q c) (r c) (s c) t m (L c) k)
    (hl : ∀ c, (lineGroup a c).card ≤ L c) :
    let x := fun i => linePoint (q (a i)) (y i)
    ‖(vandermonde x).det * (Matrix.of fun i j => x i ^ (e j).val).det /
        (∏ i, ∏ u, (x i - (t u : ℂ)) ^ m u)‖ ≤
      (2 * 121 ^ k * ∏ c, groupCost (q c) (r c) (ρ c) t m k (lineGroup a c).card (L c)) *
        ∏ i, lineDensity (r (a i)) (y i) := by
  refine (separated_kernel (e:=e) a q r s ρ y t m L hinj hρ hq hr hs hb hg hd hL).trans ?_
  have hprice (c : Fin 3) : 0 ≤ linePrice (q c) (ρ c) t m k (lineGroup a c).card :=
    div_nonneg (pow_nonneg (hp c) _) (pow_nonneg (Real.exp_pos _).le _)
  rw [mul_assoc (2 * 121 ^ k), ← group_densities a r y, ← prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg zero_le_two (pow_nonneg (by norm_num) _))
  refine prod_le_prod₀ (fun c _ => mul_nonneg (hprice c) (div_nonneg (sq_nonneg _)
    (prod_nonneg (fun _ _ => pow_nonneg (lineWeight_pos _ _).le _)))) (fun c _ => ?_)
  rw [groupCost, mul_assoc]
  have h := line_sample_decay (hr c) (groupHeights a y c) (L c - (lineGroup a c).card)
  rw [Nat.add_sub_of_le (hl c)] at h
  exact mul_le_mul_of_nonneg_left h (hprice c)

theorem weighted_line_majorant (e : Fin k ↪ Fin (k+2)) (a : Fin k → Fin 3)
    (q r s ρ c : Fin 3 → ℝ) (y : Fin k → ℝ) (t : Fin 4 → ℝ) (m : Fin 4 → ℕ) (L : Fin 3 → ℕ)
    (hinj : Function.Injective q) (hρ : ∀ i j, i ≠ j → (q j - q i)^2 = ρ i * ρ j)
    (hp : ∀ i, 0 ≤ ρ i) (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
    (hb : ∀ i, (1+q i)^2 + (s i)^2 ≤ 121)
    (hg : ∀ i j, i ≠ j → (s i)^2 + (s j)^2 ≤ (q i - q j)^2)
    (hd : ∀ i u, r i ≤ |q i - t u|)
    (hL : ∀ i, Available (q i) (r i) (s i) t m (L i) k)
    (hl : ∀ i, k ≤ L i) (hc : ∀ i, 0 ≤ c i) :
    let x := fun i => linePoint (q (a i)) (y i)
    ‖(∏ i, lineSample (q (a i)) (r (a i)) (c (a i)) t m (y i)) *
        ((vandermonde x).det * (Matrix.of fun i j => x i ^ (e j).val).det)‖ ≤
      2 * 121 ^ k * ∏ i, (6 * c i) ^ (lineGroup a i).card *
        groupCost (q i) (r i) (ρ i) t m k (lineGroup a i).card (L i) := by
  intro x
  let B := fun i => lineDensity (r (a i)) (y i)
  let N := ∏ i, 6 * c (a i)
  have hB (i) : 0 < B i := lineDensity_pos (hr _) _
  have hBp : 0 < ∏ i, B i := prod_pos (fun i _ => hB i)
  have hN : 0 ≤ N := prod_nonneg (fun _ _ => mul_nonneg (by norm_num) (hc _))
  have hcard (i : Fin 3) : (lineGroup a i).card ≤ L i :=
    (card_le_univ _).trans ((Fintype.card_fin k).le.trans (hl i))
  have hg₀ := line_majorant e a q r s ρ y t m L hinj hρ hp hq hr hs hb hg hd hL hcard
  have hn : N = ∏ i, (6 * c i) ^ (lineGroup a i).card := by
    simpa only [lineGroup, prod_const] using
      (prod_fiberwise' univ a (fun i => 6 * c i)).symm
  refine (sample_factor (fun i => c (a i)) B
    (fun i => ∏ u, (x i - (t u : ℂ)) ^ m u)
    ((vandermonde x).det * (Matrix.of fun i j => x i ^ (e j).val).det)
    (fun i => hc _) hB).trans_le ?_
  refine (mul_le_mul_of_nonneg_left hg₀ (div_nonneg hN hBp.le)).trans_eq ?_
  have he (z : ℝ) : N / (∏ i, B i) * (z * ∏ i, B i) = N * z := by
    rw [mul_comm z, ← mul_assoc, div_mul_cancel₀ _ hBp.ne']
  rw [he, hn, prod_mul_distrib]
  ac_rfl

theorem three_line_minor {k : ℕ} (D P : ℂ[X]) (e : Fin k ↪ Fin (k+2))
    (q r s ρ c : Fin 3 → ℝ) (t : Fin 4 → ℝ) (m : Fin 4 → ℕ) (L : Fin 3 → ℕ)
    (hinj : Function.Injective q) (hρ : ∀ i j, i ≠ j → (q j - q i)^2 = ρ i * ρ j)
    (hp : ∀ i, 0 ≤ ρ i) (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
    (hb : ∀ i, (1+q i)^2 + (s i)^2 ≤ 121)
    (hg : ∀ i j, i ≠ j → (s i)^2 + (s j)^2 ≤ (q i - q j)^2)
    (hd : ∀ i u, r i ≤ |q i - t u|)
    (hL : ∀ i, Available (q i) (r i) (s i) t m (L i) k)
    (hl : ∀ i, k ≤ L i) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ Q : ℂ[X], Q.natDegree ≤ 2*k → ∃ i : Fin 3, ∃ y : ℝ,
      ‖((Q*P) %ₘ D).coeff (D.natDegree-1)‖ ≤
        ‖lineSample (q i) (r i) (c i) t m y * Q.eval (linePoint (q i) y)‖) :
    ∃ l : Fin 3 → ℕ, (∑ i, l i) = k ∧
      (k.factorial : ℝ) * ‖((hankel D P k).submatrix id e).det‖ ≤
        2 * 121 ^ k * ∏ i, (6 * c i) ^ l i *
          groupCost (q i) (r i) (ρ i) t m k (l i) (L i) := by
  let x (j : Fin 3 × ℝ) := linePoint (q j.1) j.2
  let w (j : Fin 3 × ℝ) := lineSample (q j.1) (r j.1) (c j.1) t m j.2
  obtain ⟨f,hf⟩ := Select.hankel_bound D P e x w (fun Q hQ => by
    obtain ⟨i,y,he⟩ := h Q hQ
    exact ⟨(i,y),he⟩)
  let a := fun i => (f i).1
  let y := fun i => (f i).2
  rw [norm_mul, Complex.norm_natCast] at hf
  exact ⟨fun i => (lineGroup a i).card, lineGroup_total a,
    hf.trans (weighted_line_majorant e a q r s ρ c y t m L hinj hρ hp hq hr hs hb hg hd hL hl hc)⟩

end Erdos699.Peaks.Eight.FourPoint.Reserve
