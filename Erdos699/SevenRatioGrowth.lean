module

public import Erdos699.SevenFloorRatio
import all Erdos699.TenMode

/-!
# Growth of a balanced factorial ratio

Two applications of the multinomial expansion bound an arbitrary
balanced factorial ratio above and below. The loss is a polynomial
in the Padé index. Two exact integer comparisons at the starting
index absorb it into the exponential factor at every larger index.
-/

@[expose] public section
namespace Erdos699.Pade.FloorRatio
open Finset

def wt (A : List ℕ) := (A.map fun a => a^a).prod

private theorem self_pos (n : ℕ) : 0 < n^n := by
  cases n with
  | zero => decide
  | succ n => exact pow_pos (by omega) _

private theorem pair (a b r : ℕ) :
    (a^a*b^b)^r * ((a+b)*r).factorial ≤
      ((a+b)^(a+b))^r * ((a*r).factorial*(b*r).factorial) ∧
    ((a+b)^(a+b))^r * ((a*r).factorial*(b*r).factorial) ≤
      ((a+b)*r+1) * ((a^a*b^b)^r * ((a+b)*r).factorial) := by
  by_cases h0 : b = 0
  · subst b
    simp only [pow_zero, zero_mul, add_zero, Nat.factorial_zero, mul_one]
    exact ⟨le_rfl, Nat.le_mul_of_pos_left _ (by omega)⟩
  have hm := Ten.mode (a := a) (w := b) (u := a*r) (v := b*r)
    (Nat.pos_of_ne_zero h0) (by ring)
  have hu : a^(a*r)*b^(b*r)*(a*r+b*r).choose (a*r) ≤ (a+b)^(a*r+b*r) := by
    rw [add_pow]
    have h := single_le_sum
      (s := range (a*r+b*r+1))
      (f := fun k => a^k*b^(a*r+b*r-k)*((a*r+b*r).choose k : ℕ))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : a*r < a*r+b*r+1))
    simpa only [Nat.add_sub_cancel_left, Nat.cast_id] using h
  have he := Nat.choose_mul_factorial_mul_factorial (show a*r ≤ a*r+b*r by omega)
  rw [Nat.add_sub_cancel_left] at he
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, add_mul, ← he, ← mul_assoc, ← mul_assoc]
  constructor
  · simpa only [mul_assoc] using (Nat.mul_le_mul_right (b*r).factorial (Nat.mul_le_mul_right (a*r).factorial hu))
  · simpa only [mul_assoc] using
      (Nat.mul_le_mul_right (b*r).factorial (Nat.mul_le_mul_right (a*r).factorial hm))

private theorem multi (A : List ℕ) (r : ℕ) :
    (wt A)^r * (A.sum*r).factorial ≤ (A.sum^A.sum)^r * fact A r ∧
    (A.sum^A.sum)^r * fact A r ≤
      (A.sum*r+1)^A.length * ((wt A)^r * (A.sum*r).factorial) := by
  induction A with
  | nil => simp [fact,wt]
  | cons a A ih =>
    obtain ⟨h1,h2⟩ := pair a A.sum r
    let u := a^a
    let v := A.sum^A.sum
    let w := (a+A.sum)^(a+A.sum)
    let M := (a*r).factorial
    let N := (A.sum*r).factorial
    let T := ((a+A.sum)*r).factorial
    let K := (a+A.sum)*r+1
    have hp : 0 < v^r * N := Nat.mul_pos (pow_pos (self_pos _) _) (Nat.factorial_pos _)
    have hf : A.sum*r+1 ≤ K := by unfold K; rw [add_mul]; omega
    change (u*v)^r * T ≤ w^r * (M*N) at h1
    change w^r * (M*N) ≤ K * ((u*v)^r*T) at h2
    change (u * wt A)^r * T ≤ w^r * (M * fact A r) ∧
      w^r * (M * fact A r) ≤ K^(A.length+1) * ((u * wt A)^r * T)
    rw [mul_pow] at h1 h2 ⊢
    constructor
    · apply Nat.le_of_mul_le_mul_right _ hp
      calc
        _ = (u^r*v^r*T) * ((wt A)^r*N) := by ring
        _ ≤ (w^r*(M*N)) * (v^r*fact A r) := Nat.mul_le_mul h1 ih.1
        _ = _ := by ring
    · apply Nat.le_of_mul_le_mul_right _ hp
      calc
        _ = (w^r*(M*N)) * (v^r*fact A r) := by ring
        _ ≤ (K * (u^r*v^r*T)) * (K^A.length * ((wt A)^r*N)) :=
          Nat.mul_le_mul h2 (ih.2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hf _)))
        _ = _ := by rw [pow_succ]; ring

private theorem polynomial {k t A B r d : ℕ} (ht : 0 < t)
    (h0 : (k*t)^d * A^t ≤ B^t) (h1 : (t+1)^d * A ≤ t^d * B)
    (hr : t ≤ r) : (k*r)^d * A^r ≤ B^r := by
  induction r, hr using Nat.le_induction with
  | base => exact h0
  | succ r hr ih =>
    have h : (r+1)^d * A ≤ r^d * B := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos ht d)
      calc
        _ = ((r+1)*t)^d * A := by rw [mul_pow]; ring
        _ ≤ ((t+1)*r)^d * A := Nat.mul_le_mul_right _
          (Nat.pow_le_pow_left (by rw [add_mul,add_mul,one_mul,one_mul,Nat.mul_comm r t]; omega) _)
        _ = r^d * ((t+1)^d * A) := by rw [mul_pow]; ring
        _ ≤ r^d * (t^d * B) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    calc
      _ = (k^d * A^r) * ((r+1)^d * A) := by rw [pow_succ A, mul_pow]; ring
      _ ≤ (k^d * A^r) * (r^d * B) := Nat.mul_le_mul_left _ h
      _ = ((k*r)^d * A^r) * B := by rw [mul_pow]; ring
      _ ≤ B^r * B := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

def ratio (A B : List ℕ) (y L t : ℕ) : Prop :=
  let k := max y B.sum + 1
  let d := B.length + 1
  0 < t ∧ A.sum = B.sum ∧ (k*t)^d * (wt B * L)^t ≤ (wt A)^t ∧
    (t+1)^d * (wt B * L) ≤ t^d * wt A

instance (A B : List ℕ) (y L t : ℕ) : Decidable (ratio A B y L t) := by
  unfold ratio
  dsimp only
  infer_instance

theorem ratio_bound {A B : List ℕ} {y L t r : ℕ} (h : ratio A B y L t) (hr : t ≤ r) :
    (fact B r * (y*r+1)) * L^r ≤ fact A r := by
  obtain ⟨ht,he,h0,h1⟩ := h
  have h2 := polynomial ht h0 h1 hr
  let K := (max y B.sum+1)*r
  have hy : y*r+1 ≤ K := by
    have := Nat.mul_le_mul_right r (le_max_left y B.sum)
    unfold K; rw [add_mul, one_mul]; omega
  have hb : B.sum*r+1 ≤ K := by
    have := Nat.mul_le_mul_right r (le_max_right y B.sum)
    unfold K; rw [add_mul, one_mul]; omega
  have hA := (multi A r).1
  rw [he] at hA
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (self_pos B.sum) r)
  calc
    _ = ((B.sum^B.sum)^r * fact B r) * ((y*r+1) * L^r) := by ring
    _ ≤ ((B.sum*r+1)^B.length * ((wt B)^r * (B.sum*r).factorial)) * (K * L^r) :=
      Nat.mul_le_mul (multi B r).2 (Nat.mul_le_mul_right _ hy)
    _ ≤ (K^B.length * ((wt B)^r * (B.sum*r).factorial)) * (K * L^r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _))
    _ = (K^(B.length+1) * (wt B * L)^r) * (B.sum*r).factorial := by
      rw [pow_succ, mul_pow (wt B) L]; ring
    _ ≤ (wt A)^r * (B.sum*r).factorial := Nat.mul_le_mul_right _ h2
    _ ≤ _ := hA

theorem common {A B : List ℕ} {x y z L t r s : ℕ} (ht : test x y z A B = true)
    (hg : ratio A B y L t) (hr : t ≤ r) (hs : s ≤ 1) (a b d : ℤ) :
    Slot.common (x*r) (y*r+s) (z*r) (L^r) a b d :=
  ⟨fact B r * (y*r+1), fact A r, Nat.mul_pos (fact_pos _ _) (by omega),
    ratio_bound hg hr, form_dvd ht hs (.inl ⟨rfl,rfl⟩) b (-d),
    form_dvd ht hs (.inr ⟨rfl,rfl⟩) a d⟩

end Erdos699.Pade.FloorRatio
