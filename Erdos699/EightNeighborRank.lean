module

public import Erdos699.EightNext25RankIntegral
public import Erdos699.EightNeighborLocal
public import Erdos699.EightHkPairRank
import all Erdos699.EightHkPairRank
import all Erdos699.EightFourMinor
import Mathlib.Tactic.Positivity

/-!
# A common minor for both consecutive-pole triples

A common multiple of the distances is 2^4 * 3^7 * 5^4 * 7^2.
Hence the scaled interpolant retains every good-prime rank estimate.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Neighbors
open Polynomial Nine FourPoint

set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

def shifts (n b : ℕ) (w : Quad) : Fin 4 → ℕ := ![0,n-b,n-w.c,0]

def target (n b : ℕ) (w : Quad) (i : Fin 4) : ℚ := shifts n b w i

theorem some_target (f : Frame) (n b : ℕ) (w : Quad) (m : Fin 4 → ℕ) :
    ∃ P : ℚ[X], ∀ i, (X-C (f.point i))^(m i) ∣ P-C (target n b w i) := by
  obtain ⟨P,hP⟩ := interpolate_on f.injective (target n b w) m Finset.univ
  exact ⟨P,fun i => hP i (Finset.mem_univ _)⟩

private def points (f : Frame) (i : Fin 4) : ℤ := f.nodes i

private def factor (m : Fin 4 → ℕ) := ((1071630000:ℤ)^(∑ a, m a))^(∑ a, m a)

private theorem points_cast (f : Frame) (i : Fin 4) : (points f i : ℚ) = f.point i := by
  rw [points, Int.cast_natCast, Frame.point]

private theorem points_injective (f : Frame) : Function.Injective (points f) := by
  intro i j h
  apply f.injective
  rw [← points_cast, ← points_cast, h]

private theorem supports {p : ℕ} (h : p.Prime) (hd : p ∣ 1071630000) :
    p ∈ ({2,3,5,7} : Finset ℕ) := by
  rw [show (1071630000:ℕ) = 2^4 * 3^7 * 5^4 * 7^2 by decide] at hd
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases h.dvd_mul.mp hd with h₂₃₅ | h₇
  · rcases h.dvd_mul.mp h₂₃₅ with h₂₃ | h₅
    · rcases h.dvd_mul.mp h₂₃ with h₂ | h₃
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq h (by decide : Nat.Prime 2)).mp
          (h.dvd_of_dvd_pow h₂))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq h (by decide : Nat.Prime 3)).mp
          (h.dvd_of_dvd_pow h₃)))
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq h (by decide : Nat.Prime 5)).mp
        (h.dvd_of_dvd_pow h₅))))
  · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq h (by decide : Nat.Prime 7)).mp
      (h.dvd_of_dvd_pow h₇))))

private theorem away {p : ℕ} (h : p.Prime) (hp : 9 < p) : ¬ p ∣ 1071630000 := by
  intro hd
  have hm := supports h hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  omega

private theorem distinct_mod (f : Frame) {p : ℕ} (h : p.Prime) (hp : 9 < p) :
    Function.Injective (fun i => (points f i : ZMod p)) := by
  intro i j he
  by_contra hn
  have hd : (p:ℤ) ∣ points f i - points f j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr he
  have hL : (p:ℤ) ∣ 1071630000 := hd.trans (f.dist i j hn)
  exact away h hp (by exact_mod_cast hL)

private theorem cancel_factor {m : Fin 4 → ℕ} {k p b : ℕ} {q : ℚ} {a : ℤ}
    (h : p.Prime) (hp : 9 < p) (he : (a:ℚ) = (factor m:ℚ)^k * q)
    (hd : (p:ℤ)^b ∣ a) : (p:ℤ)^b ∣ q.num := by
  have he' : a * (q.den:ℤ) = factor m ^ k * q.num := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [he, mul_assoc, Rat.mul_den_eq_num]
  have hL : IsCoprime (p:ℤ) 1071630000 := (h.coprime_iff_not_dvd.mpr (away h hp)).isCoprime
  have hc : IsCoprime ((p:ℤ)^b) (factor m ^ k) := hL.pow.pow_right.pow_right
  exact hc.dvd_of_dvd_mul_left (he' ▸ hd.mul_right (q.den:ℤ))

private theorem supported {m : Fin 4 → ℕ} {k : ℕ} {q : ℚ} {a : ℤ}
    (he : (a:ℚ) = (factor m:ℚ)^k * q) : q.den.primeFactors ⊆ {2,3,5,7} := by
  have hs : (factor m : ℚ)^k ≠ 0 := by unfold factor; positivity
  have hq : q = Rat.divInt a (factor m ^ k) := by
    rw [Rat.divInt_eq_div, Int.cast_pow, eq_div_iff hs, he, mul_comm]
  have hd : (q.den:ℤ) ∣ factor m ^ k := by rw [hq]; exact Rat.den_dvd _ _
  let S := ∑ a, m a
  have hdn : q.den ∣ (((1071630000:ℕ)^S)^S)^k := by
    unfold factor at hd
    exact_mod_cast hd
  intro p hp
  obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  exact supports hpr (hpr.dvd_of_dvd_pow (hpr.dvd_of_dvd_pow (hpr.dvd_of_dvd_pow (hpd.trans hdn))))

/-- One choice of columns works simultaneously at every good prime. -/
theorem good_places {f : Frame} {n b k : ℕ} {w : Quad} {m : Fin 4 → ℕ} {P : ℚ[X]}
    (hin : JointSlots.Input n w) (h₀ : k < m 0) (h₂ : k < m 2)
    (hp : ∀ i, (X - C (f.point i))^(m i) ∣ P - C (target n b w i)) :
    ∃ e : Fin k ↪ Fin (k+2),
      let q := ((hankel (denominator f.point m) P k).submatrix id e).det
      q ≠ 0 ∧ q.den.primeFactors ⊆ {2,3,5,7} ∧
      ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 9 < p) →
        (∏ p ∈ s, p^(best m p k)) ≤ q.num.natAbs * (∏ p ∈ s, p)^2 := by
  let v (i : Fin 4) : ℤ := shifts n b w i
  obtain ⟨N,hN⟩ := scaled_interpolant_of_dvd 1071630000 (points f) v m f.dist
  let c (i : Fin 4) := factor m * v i
  have hc : c 0 ≠ c 2 := by
    have hs : factor m ≠ 0 := by unfold factor; positivity
    have hw : w.c ≤ 7 := hin.small.2.2.1
    have h14 := hin.hn14
    change factor m * ((0:ℕ):ℤ) ≠ factor m * ((n-w.c:ℕ):ℤ)
    exact fun he => (by omega : ((0:ℕ):ℤ) ≠ ((n-w.c:ℕ):ℤ)) (mul_left_cancel₀ hs he)
  obtain ⟨e,he⟩ := Pair.integral_minor_active (points_injective f) hc h₀ h₂ hN
  let a := ((integralHankel (points f) m N k).submatrix id e).det
  let q := ((hankel (denominator f.point m) P k).submatrix id e).det
  have hscale : (a:ℚ) = (factor m:ℚ)^k * q := by
    have hvc (i : Fin 4) : (v i : ℚ) = target n b w i := Int.cast_natCast _
    change Int.castRingHom ℚ ((integralHankel (points f) m N k).submatrix id e).det = _
    rw [RingHom.map_det_submatrix, scaled_hankel_of_contact (L:=factor m)
      f.injective (points_cast f) hvc hN hp]
    change ((factor m:ℚ) • (hankel (denominator f.point m) P k).submatrix id e).det = _
    rw [Matrix.det_smul, Fintype.card_fin]
  have hq : q ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hscale
    exact he (by exact_mod_cast hscale : a = 0)
  refine ⟨e,hq,supported hscale,fun s hs => ?_⟩
  have hnum : q.num ≠ 0 := fun h => hq (Rat.num_eq_zero.mp h)
  have hv : (∏ p ∈ s, (p:ℤ)^(best m p k - 2)) ∣ q.num := by
    refine Finset.prod_dvd_of_coprime (fun p h₁ r h₂ hne => ?_) (fun p h₁ => ?_)
    · exact ((Nat.coprime_primes (hs p h₁).1 (hs r h₂).1).mpr hne).isCoprime.pow
    · rcases le_or_gt (best m p k) 2 with hl | hl
      · simp [Nat.sub_eq_zero_of_le hl]
      obtain ⟨J,hJ⟩ := exponent hl
      obtain ⟨hpr,h9⟩ := hs p h₁
      let : Fact p.Prime := ⟨hpr⟩
      apply cancel_factor hpr h9 hscale
      exact prime_power (p:=p) (c:=c) e (fun i => m i / p) (fun i => m i % p) J
        (distinct_mod f hpr h9) (fun i => (Nat.div_add_mod _ _).symm)
        (fun i => Nat.mod_lt _ hpr.pos) hN hJ.1 hJ.2
  have hnat : ((∏ p ∈ s, p^(best m p k - 2) : ℕ) : ℤ) ∣ q.num := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using hv
  have hle : (∏ p ∈ s, p^(best m p k - 2)) ≤ q.num.natAbs := by
    apply Nat.le_of_dvd (Int.natAbs_pos.mpr hnum)
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hnat
  refine le_trans ?_ (Nat.mul_le_mul_right _ hle)
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun p hmem => ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (hs p hmem).1.pos (by omega)

open Finset Real in
theorem log_den {q : ℚ} (hs : q.den.primeFactors ⊆ {2,3,5,7}) :
    log (q.den:ℝ) = (q.den.factorization 2:ℝ)*log 2 +
      (q.den.factorization 3:ℝ)*log 3 + (q.den.factorization 5:ℝ)*log 5 +
      (q.den.factorization 7:ℝ)*log 7 := by
  have he : q.den = ∏ p ∈ ({2,3,5,7} : Finset ℕ), p^q.den.factorization p := by
    refine (Nat.prod_primeFactors_pow_factorization q.den_ne_zero).trans (prod_subset hs ?_)
    intro p _ h
    rw [← Nat.support_factorization] at h
    rw [Finsupp.notMem_support_iff.mp h, pow_zero]
  have hc : (q.den:ℝ) = 2^q.den.factorization 2 *
      (3^q.den.factorization 3 * (5^q.den.factorization 5 * 7^q.den.factorization 7)) := by
    simp only [prod_insert (by decide : (2:ℕ) ∉ ({3,5,7}:Finset ℕ)),
      prod_insert (by decide : (3:ℕ) ∉ ({5,7}:Finset ℕ)),
      prod_insert (by decide : (5:ℕ) ∉ ({7}:Finset ℕ)), prod_singleton] at he
    exact_mod_cast he
  rw [hc, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow]
  simp only [add_assoc]

/-- A uniform rank estimate gives a logarithmic lower bound on the chosen numerator. -/
theorem ranked_minor {f : Frame} {n b x y z k r B R : ℕ} {w : Quad} {P : ℚ[X]}
    (hrank : PairRank x y z 0 k r B) (hR : r ≤ R) (hR₀ : 0 < R)
    (hin : JointSlots.Input n w) (hx : k < x) (hz : k < z)
    (hp : ∀ i, (X - C (f.point i))^(![x*R,y*R,z*R,0] i) ∣ P - C (target n b w i)) :
    ∃ e : Fin (k*R) ↪ Fin (k*R+2),
      let q := ((hankel (denominator f.point ![x*R,y*R,z*R,0]) P (k*R)).submatrix id e).det
      q ≠ 0 ∧ q.den.primeFactors ⊆ {2,3,5,7} ∧
      (B:ℝ)/1000000 * ((k*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ) ≤ Real.log (q.num.natAbs:ℝ) := by
  obtain ⟨e,hq,hs,hd⟩ := good_places (m:=![x*R,y*R,z*R,0]) (k:=k*R)
    hin (Nat.mul_lt_mul_of_pos_right hx hR₀) (Nat.mul_lt_mul_of_pos_right hz hR₀) hp
  refine ⟨e,hq,hs,hrank hR (Int.natAbs_pos.mpr (fun h => hq (Rat.num_eq_zero.mp h))) ?_⟩
  rw [Nat.zero_mul]
  exact hd

end Erdos699.Peaks.Eight.Hk.Neighbors
