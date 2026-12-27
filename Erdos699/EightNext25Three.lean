module

public import Erdos699.EightNext25Det
public import Erdos699.EightFourLocalAway
public import Erdos699.EightHkPairParts
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The cost of the difference between 125 and 128

The fourth node is only a placeholder of order zero. At zero the prescribed
value vanishes. The two remaining nodes have distance three, so translation
to 125 gains one unit of 3-adic valuation per degree.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25
open Polynomial Finset FourPoint FourPoint.Local

set_option maxHeartbeats 2600000
set_option Elab.async false

def nodes25 : Fin 4 → ℕ := ![0,125,128,120]
def t25 : Fin 4 → ℚ := ![0,125,128,120]

theorem nodes25_cast (i : Fin 4) : (nodes25 i : ℚ) = t25 i := by
  fin_cases i <;> norm_num [nodes25, t25]

theorem t25_injective : Function.Injective t25 := by
  have h : Function.Injective nodes25 := by unfold Function.Injective; decide +kernel
  intro i j he
  rw [← nodes25_cast, ← nodes25_cast] at he
  exact h (Nat.cast_injective (R:=ℚ) he)

theorem distances_dvd : ∀ i j : Fin 4, i ≠ j →
    ((nodes25 i:ℤ) - nodes25 j) ∣ 48000 := by decide +kernel

private def v3 : Fin 4 → Fin 4 → ℤ :=
  ![![0,0,0,1], ![0,0,1,0], ![0,1,0,0], ![1,0,0,0]]

private theorem unit3 (n : ℕ) (h : ¬3 ∣ n) : padicValRat 3 n = 0 := by
  rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd h, Nat.cast_zero]

private theorem dist3 (i j : Fin 4) : padicValRat 3 (t25 i - t25 j) = v3 i j := by
  have h3 : padicValRat 3 3 = 1 := by simpa using padicValRat.self (by decide : 1 < 3)
  have h5 : padicValRat 3 5 = 0 := by simpa using unit3 5 (by decide)
  have h8 : padicValRat 3 8 = 0 := by simpa using unit3 8 (by decide)
  have h40 : padicValRat 3 40 = 0 := by simpa using unit3 40 (by decide)
  have h120 : padicValRat 3 120 = 1 := by
    rw [show (120:ℚ) = 3*40 by norm_num, padicValRat.mul (by norm_num) (by norm_num), h3, h40]
    norm_num
  have h125 : padicValRat 3 125 = 0 := by simpa using unit3 125 (by decide)
  have h128 : padicValRat 3 128 = 0 := by simpa using unit3 128 (by decide)
  fin_cases i <;> fin_cases j <;>
    norm_num [t25,v3,h3,h5,h8,h120,h125,h128,padicValRat.neg]

private theorem exact3 (m : Fin 4 → ℕ) (i : Fin 4) :
    Exact 3 (t25 i) 1 (∑ j, (m j:ℤ)*v3 i j) (away t25 m i) := by
  have hd : v3 i i = 0 := by fin_cases i <;> rfl
  have he : ∑ j, (m j:ℤ)*v3 i j = ∑ j ∈ univ.erase i, (m j:ℤ)*v3 i j := by
    rw [sum_erase_eq_sub (mem_univ i), hd, mul_zero, sub_zero]
  rw [he]
  unfold away
  apply Exact.prod
  intro j hj
  apply Exact.pow
  have hn : t25 i - t25 j ≠ 0 :=
    sub_ne_zero.mpr (t25_injective.ne (mem_erase.mp hj).1.symm)
  have hb : Bound 3 (v3 i j) (t25 i - t25 j) := Or.inr (dist3 i j).ge
  have hle : v3 i j ≤ 1 := (by decide : ∀ u v, v3 u v ≤ 1) i j
  refine ⟨Weight.taylor_linear hb hle, ?_, ?_⟩
  · simpa only [eval_sub, eval_X, eval_C] using hn
  · rw [eval_sub, eval_X, eval_C, dist3]

variable {m : Fin 4 → ℕ} {P : ℚ[X]} {c : Fin 4 → ℚ}

theorem moments_three (hm : 0 < m 0) (hz : m 3 = 0)
    (hc : c 0 = 0) (hi : ∀ i, Bound 3 0 (c i))
    (hp : ∀ i, (X-C (t25 i))^(m i) ∣ P-C (c i)) (j : ℕ) :
    Bound 3 (1-((m 1:ℤ)+m 2)+j)
      (atInfinity (denominator t25 m) P ((X-C 125)^j)) := by
  obtain ⟨R, hd, hr, hs⟩ := Pair.sum_active t25_injective hm hp ((X-C 125)^j)
  rw [atInfinity_apply, hs]
  apply Bound.sum
  intro i _
  rcases hd i with h|h
  · left
    rw [h,coeff_zero]
  have H := exact3 m i
  let z := 1-((m 1:ℤ)+m 2)+j
  have hmi := Nat.zero_lt_of_lt h
  have hw : ∃ a : ℤ, Weight 3 1 a (taylor (t25 i) (C (c i) * (X-C 125)^j)) ∧
      z ≤ a - (∑ u, (m u:ℤ)*v3 i u) - 1*((m i-1:ℕ):ℤ) := by
    by_cases h0 : i = 0
    · subst i
      refine ⟨z + (∑ u, (m u:ℤ)*v3 0 u) + ((m 0-1:ℕ):ℤ), ?_, by omega⟩
      rw [hc, map_zero, zero_mul, map_zero]
      intro l
      left
      rw [coeff_zero]
    have h3 : i ≠ 3 := by intro he; subst i; omega
    have ha : Bound 3 1 (t25 i - 125) := by
      fin_cases i
      · exact (h0 rfl).elim
      · exact Or.inl (sub_self _)
      · right
        change 1 ≤ padicValRat 3 (t25 2 - t25 1)
        rw [dist3]
        decide
      · exact (h3 rfl).elim
    refine ⟨0+(j:ℤ)*1, ?_, ?_⟩
    · rw [taylor_mul,taylor_C,taylor_pow]
      exact (Weight.constant (hi i) 1).mul ((Weight.taylor_linear ha le_rfl).pow j)
    · rw [Int.ofNat_sub hmi, Nat.cast_one]
      unfold z
      fin_cases i <;> simp [v3, Fin.sum_univ_four] at h0 h3 ⊢ <;> omega
  obtain ⟨a,ha,hl⟩ := hw
  exact (local_coefficient H.weight H.ne H.valuation ha (hr i) h).weaken hl

theorem minor_three {k : ℕ} (hm : 0 < m 0) (hz : m 3 = 0)
    (hc : c 0 = 0) (hi : ∀ i, Bound 3 0 (c i))
    (hp : ∀ i, (X-C (t25 i))^(m i) ∣ P-C (c i))
    (col : Fin k ↪ Fin (k+2)) :
    Bound 3 ((k:ℤ)*((k:ℤ)-((m 1:ℤ)+m 2)))
      ((hankel (denominator t25 m) P k).submatrix id col).det := by
  refine translated_hankel (denominator t25 m) P 125 ((m 1:ℤ)+m 2) ?_ col
  intro j
  simpa only [Int.cast_ofNat] using moments_three hm hz hc hi hp j

theorem denominator_three {k : ℕ} (hm : 0 < m 0) (hz : m 3 = 0)
    (hc : c 0 = 0) (hi : ∀ i, Bound 3 0 (c i))
    (hp : ∀ i, (X-C (t25 i))^(m i) ∣ P-C (c i))
    (col : Fin k ↪ Fin (k+2)) (hk : k ≤ m 1 + m 2) :
    let q := ((hankel (denominator t25 m) P k).submatrix id col).det
    q.den.factorization 3 ≤ k * (m 1 + m 2 - k) := by
  intro q
  have hb : Bound 3 ((k:ℤ)*((k:ℤ)-((m 1:ℤ)+m 2))) q := minor_three hm hz hc hi hp col
  have h3 : Nat.Prime 3 := by decide
  rcases hb with hq|hv
  · simp [hq]
  rcases q.num_or_den_zero_padicVal h3 with hu | hd
  · simp only [padicValRat_def, hu, Nat.multiplicity_eq_factorization h3, Nat.cast_zero,
      zero_sub] at hv
    apply Int.ofNat_le.mp
    rw [Nat.cast_mul, Int.ofNat_sub hk, Nat.cast_add]
    rw [show (k:ℤ) * ((m 1:ℤ)+m 2-k) = -((k:ℤ)*((k:ℤ)-((m 1:ℤ)+m 2))) by ring]
    omega
  · rw [Nat.multiplicity_eq_factorization h3] at hd
    rw [hd]
    exact Nat.zero_le _

end Erdos699.Peaks.Eight.Hk.Next25
