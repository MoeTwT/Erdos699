module

public import Erdos699.EightSoloGridLines
public import Erdos699.EightJointLattice
import all Erdos699.EightLineCover
import Mathlib.Algebra.Field.ZMod

/-!
# Stability of the digit lattice under deletion

Any family of discarded full prime powers of product at most n^1.071910
leaves a primitive affine lattice. In particular every ordinary grid
line may be removed. Descending on the modulus treats integral forms
even when neither coefficient is a unit.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm.SoloGrid
open Finset Slots PairMass LineCover

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

variable {n j M m : ℕ} {a b c : ℤ}

private theorem prime_saturated (h : Fails n j) (hp : m.Prime)
    (hM0 : 0 < M) (hM : M^1000000 ≤ n^1071910)
    (hc : ∀ p ∈ primes n, ¬ top n 8 p ∣ M →
      (m:ℤ) ∣ a*off n p + b*off j p + c) :
    (m:ℤ) ∣ a ∧ (m:ℤ) ∣ b ∧ (m:ℤ) ∣ c := by
  let _ : Fact m.Prime := ⟨hp⟩
  have he (p : ℕ) (hpr : p ∈ primes n) (hd : ¬ top n 8 p ∣ M) :
      (a:ZMod m)*(n%p:ℕ) + (b:ZMod m)*(j%p:ℕ) + c = 0 := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc p hpr hd)
    simp only [off,Int.cast_add,Int.cast_mul,Int.cast_natCast] at hh
    exact hh
  have hb : (b:ZMod m) = 0 := by
    by_contra hne
    obtain ⟨p,hpr,hd,hn⟩ := modular_escape h hp.two_le hM0 hM
      (-(a:ZMod m)/b).val (-(c:ZMod m)/b).val
    apply hn
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    apply mul_left_cancel₀ hne
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne]
    have hh := he p hpr hd
    calc
      (b:ZMod m)*(j%p:ℕ) = (a:ZMod m)*(n%p:ℕ) + (b:ZMod m)*(j%p:ℕ) + c -
          a*(n%p:ℕ) - c := by ring
      _ = _ := by rw [hh]; ring
  have ha : (a:ZMod m) = 0 := by
    by_contra hne
    obtain ⟨p,hpr,hd,hn⟩ := vertical_escape h hp.two_le hM0 hM (-(c:ZMod m)/a).val
    apply hn
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, eq_div_iff hne, mul_comm]
    have hh := he p hpr hd
    rw [hb,zero_mul,add_zero] at hh
    exact eq_neg_of_add_eq_zero_left hh
  obtain ⟨p,hpr,hd,_⟩ := vertical_escape h hp.two_le hM0 hM 0
  have hz := he p hpr hd
  rw [ha,hb,zero_mul,zero_mul,zero_add,zero_add] at hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz⟩

theorem saturated_after (h : Fails n j) (hm : 0 < m)
    (hM0 : 0 < M) (hM : M^1000000 ≤ n^1071910)
    (hc : ∀ p ∈ primes n, ¬ top n 8 p ∣ M →
      (m:ℤ) ∣ a*off n p + b*off j p + c) :
    (m:ℤ) ∣ a ∧ (m:ℤ) ∣ b ∧ (m:ℤ) ∣ c := by
  induction m using Nat.strong_induction_on generalizing a b c with
  | ind m ih =>
    by_cases h1 : m = 1
    · simp [h1]
    obtain ⟨q,hq,hqm⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨⟨a',rfl⟩,⟨b',rfl⟩,⟨c',rfl⟩⟩ :=
      prime_saturated (a:=a) (b:=b) (c:=c) h hq hM0 hM
        (fun p hp hd => (Int.natCast_dvd_natCast.mpr hqm).trans (hc p hp hd))
    obtain ⟨k,hk⟩ := hqm
    have hk0 : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hm)
    have hk' : k < m := by rw [hk]; exact lt_mul_of_one_lt_left hk0 hq.one_lt
    have hd (p : ℕ) (hp : p ∈ primes n) (he : ¬ top n 8 p ∣ M) :
        (k:ℤ) ∣ a'*off n p + b'*off j p + c' := by
      have hi := hc p hp he
      rw [hk,Nat.cast_mul,mul_assoc,mul_assoc,← mul_add,← mul_add] at hi
      exact Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hq.ne_zero : (q:ℤ) ≠ 0) hi
    obtain ⟨ha,hb,hc'⟩ := ih k hk' hk0 hd
    rw [hk,Nat.cast_mul]
    exact ⟨mul_dvd_mul_left _ ha, mul_dvd_mul_left _ hb, mul_dvd_mul_left _ hc'⟩

theorem affine_mass (h : Fails n j) (hm : 0 < m)
    (ht : ¬ ((m:ℤ) ∣ a ∧ (m:ℤ) ∣ b ∧ (m:ℤ) ∣ c)) :
    n^1071910 < (∏ p ∈ (primes n).filter (fun p =>
      ¬ (m:ℤ) ∣ a*off n p + b*off j p + c), top n 8 p)^1000000 := by
  apply outside_four (fun p => (m:ℤ) ∣ a*off n p + b*off j p + c)
  intro M hM0 hM
  by_contra! hc
  exact ht (saturated_after h hm hM0 hM hc)

private theorem small_constant {x y : ℕ} (hx : 0 < x) (hy : y ≤ x^4)
    (hn : x^100000000 ≤ n) : y^1000000 ≤ n := by
  refine (Nat.pow_le_pow_left hy 1000000).trans (le_trans ?_ hn)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hx (by decide)

private theorem line_small (h : Fails n j) {l : Line} (hl : valid l)
    (hM : M^1000000 ≤ n^71909) :
    (M * value n j l)^1000000 ≤ n^1071910 := by
  have hn := large h.1 h.2.1 h.2.2
  have hu := (value_bounds h.1 h.2.1 h.2.2 hl).2
  have hc := small_constant (by decide : 0 < 2) (by decide : 16 ≤ 2^4) hn
  rw [mul_pow]
  refine (Nat.mul_le_mul hM (Nat.pow_le_pow_left hu 1000000)).trans ?_
  rw [mul_pow]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)).trans_eq ?_
  rw [← pow_succ', ← pow_add]

/-- Delete every prime whose digit lies on one ordinary line, and an
additional product of full powers up to n^0.071909. -/
theorem saturated_off_line (h : Fails n j) (hm : 0 < m) {l : Line} (hl : valid l)
    (hM0 : 0 < M) (hM : M^1000000 ≤ n^71909)
    (hc : ∀ p ∈ primes n, ¬ top n 8 p ∣ M → ¬ hit (n%p) (j%p) l →
      (m:ℤ) ∣ a*off n p + b*off j p + c) :
    (m:ℤ) ∣ a ∧ (m:ℤ) ∣ b ∧ (m:ℤ) ∣ c := by
  have hv := (value_bounds h.1 h.2.1 h.2.2 hl).1
  apply saturated_after h hm (Nat.mul_pos hM0 hv) (line_small h hl hM)
  intro p hp hd
  exact hc p hp (fun he => hd (dvd_mul_of_dvd_left he _))
    (fun hh => hd (dvd_mul_of_dvd_right (hit_dvd h.1 h.2.1 h.2.2 hp hh) _))

end Erdos699.Peaks.Eight.JointForm.SoloGrid
