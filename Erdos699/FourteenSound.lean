module

public import Erdos699.NineIntervals
public import Erdos699.FourteenSteps

/-!
# Correctness of the two-triple interval argument

Within [2^a, 2^b), put t = ⌊7a/12⌋. At most one peak in each triple
exceeds 2^t. The six peaks therefore have product at most n²·2^(4t),
whose cube is bounded above by n^13.
-/

@[expose] public section
namespace Erdos699.Peaks.FourteenCRT
open Finset

private theorem bp_eq (p e : ℕ) : bp p e = p^e := by
  unfold bp square
  simp only [← pow_add]
  congr 1
  omega

private theorem quotient {x y z g X Y : ℕ} (h0 : z*x%y = 1)
    (h1 : g ≤ y) (h : balanced y z g = true)
    (hX : x ∣ X) (hY : y ∣ Y) (hx : 0 < X)
    (hxy : X ≤ Y + 13) (hyx : Y ≤ X + 13) : x*g ≤ X := by
  simp only [balanced, List.all_eq_true, decide_eq_true_eq, List.mem_range'_1] at h
  obtain ⟨u,rfl⟩ := hX
  have hu : 0 < u := Nat.pos_of_mul_pos_left hx
  have he : z * (x*u) % y = u % y := by
    rw [← Nat.mul_assoc, Nat.mul_mod, h0, one_mul, Nat.mod_mod]
  have hz : z*Y % y = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hY z)
  apply Nat.mul_le_mul_left
  rcases lt_trichotomy Y (x*u) with hlt | heq | hgt
  · let d := x*u - Y
    have hd : d ∈ Set.Ico 1 14 := by unfold d; constructor <;> omega
    have hv : z*d % y = u % y := by
      conv_rhs => rw [← he, show x*u = Y+d by unfold d; omega, Nat.mul_add, Nat.add_mod, hz]
      rw [zero_add, Nat.mod_mod]
    exact (h d hd).1.trans (hv.trans_le (Nat.mod_le _ _))
  · rw [← heq, hz] at he
    exact h1.trans (Nat.le_of_dvd hu (Nat.dvd_of_mod_eq_zero he.symm))
  · let d := Y - x*u
    have hd : d ∈ Set.Ico 1 14 := by unfold d; constructor <;> omega
    have hv : (u + z*d%y) % y = 0 := by
      rw [Nat.add_mod_mod, Nat.add_mod, ← he, ← Nat.add_mod, ← Nat.mul_add]
      rw [show x*u+d = Y by unfold d; omega]
      exact hz
    have he' := Nat.le_of_dvd (by omega : 0 < u + z*d%y) (Nat.dvd_of_mod_eq_zero hv)
    have := (h d hd).2
    omega

private theorem pair_sound {n t b p q e f : ℕ} (hn : 14 ≤ n) (hb : n < 2^b)
    (hc : pair t b p q e f = true) : NineCRT.peak n p ≤ 2^t ∨ NineCRT.peak n q ≤ 2^t := by
  simp only [pair, Bool.and_eq_true, bp_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨hp,hq,hpe,hqf,hx,hy,hz⟩,h⟩ := hc
  by_contra! hbig
  obtain ⟨r,hr,h1⟩ := NineCRT.witness n p
  obtain ⟨s,hs,h2⟩ := NineCRT.witness n q
  have hX := (NineCRT.forced hp (le_of_eq (pow_succ p e)) (hpe.trans_lt hbig.1)).trans h1
  have hY := (NineCRT.forced hq (le_of_eq (pow_succ q f)) (hqf.trans_lt hbig.2)).trans h2
  have hlow := quotient hz hy h hX hY (by omega) (by omega) (by omega)
  apply (not_le_of_gt hb)
  calc
    _ ≤ 2^(t-1+(b-(t-1))) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ p^(e+1)*2^(b-(t-1)) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hx
    _ ≤ n-r := hlow
    _ ≤ n := Nat.sub_le _ _

private theorem triple_sound {n t b p q r e f g : ℕ} (hn : 14 ≤ n) (hb : n < 2^b)
    (hc : triple t b p q r e f g = true) :
    NineCRT.peak n p * NineCRT.peak n q * NineCRT.peak n r ≤ n * 2^t * 2^t := by
  simp only [triple, Bool.and_eq_true] at hc
  have hrp := pair_sound hn hb hc.1.1
  have hqp := pair_sound hn hb hc.1.2
  have hrq := pair_sound hn hb hc.2
  by_cases hp : NineCRT.peak n p ≤ 2^t
  · rcases hrq with hr | hq
    · rw [mul_comm (NineCRT.peak n p)]
      exact Nat.mul_le_mul (Nat.mul_le_mul (NineCRT.peak_le hn q) hp) hr
    · rw [mul_comm _ (NineCRT.peak n r), ← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (NineCRT.peak_le hn r) hp) hq
  · exact Nat.mul_le_mul (Nat.mul_le_mul (NineCRT.peak_le hn p) (hqp.resolve_right hp))
      (hrp.resolve_right hp)

theorem step_bound {a b n : ℕ} (hc : ok a b = true) (hn : 14 ≤ n) (ha : 2^a ≤ n)
    (hb : n < 2^b) : (NineCRT.total n 14)^3 ≤ n^13 := by
  let t := 7*a/12
  simp only [ok, Bool.and_eq_true] at hc
  have h1 := triple_sound hn hb hc.1
  have h2 := triple_sound hn hb hc.2
  have he : NineCRT.total n 14 = (NineCRT.peak n 2 * NineCRT.peak n 5 * NineCRT.peak n 11) *
      (NineCRT.peak n 3 * NineCRT.peak n 7 * NineCRT.peak n 13) := by
    rw [NineCRT.total, show indices 14 = {2,3,5,7,11,13} by decide +kernel]
    simp [mul_assoc, mul_left_comm]
  have hw : 2^(12*t) ≤ n^7 := by
    calc
      _ ≤ 2^(a*7) := Nat.pow_le_pow_right (by decide) (by unfold t; omega)
      _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left ha _
  rw [he]
  calc
    _ ≤ (n * 2^t * 2^t * (n * 2^t * 2^t))^3 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul h1 h2) _
    _ = n^6 * 2^(12*t) := by rw [pow_mul']; ring
    _ ≤ n^6 * n^7 := Nat.mul_le_mul_left _ hw
    _ = _ := by rw [← pow_add]

theorem Chain.bound {a b n : ℕ} (hc : Chain a b) (hn : 14 ≤ n) (ha : 2^a ≤ n)
    (hb : n < 2^b) : (NineCRT.total n 14)^3 ≤ n^13 := by
  induction hc with
  | step h => exact step_bound h hn ha hb
  | @join x y z _ _ h₁ h₂ =>
    rcases lt_or_ge n (2^y) with hy | hy
    · exact h₁ ha hy
    · exact h₂ hy hb

end Erdos699.Peaks.FourteenCRT
