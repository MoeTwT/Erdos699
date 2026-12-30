module

public import Erdos699.EightTangentCore
public import Erdos699.EightLiftWeight
public import Mathlib.Data.Nat.Find

/-! # Measuring the missing order in two prescribed directions

Each prime may choose either direction independently. We take the largest
usable extra order up to its original depth. An order of zero is always
available, including when neither direction has an invertible denominator.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil
open Finset Slots Residual
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000

def hits (V : Field) (n j p t s e r : ℕ) : Prop :=
  r = 0 ∨ ∃ u : ℕ, u < 2 ∧ Nat.Coprime (V t s u).1 (p^e) ∧
    p^(e+r) ∣ Nat.dist ((V t s u).1*(j-s)) ((V t s u).2*(n-t))

def taken (V : Field) (n j p t s e : ℕ) : ℕ :=
  Nat.findGreatest (hits V n j p t s e) e

def missingFactor (n j : ℕ) (V : Field) (p : ℕ) : ℕ :=
  let t := slot n p
  let s := j % top n 8 p
  let e := depth n 8 p
  (p^(e - taken V n j p t s e))^(orders t / 3)

def missing (n j : ℕ) (V : Field) : ℕ :=
  ∏ p ∈ (n.choose 8).primeFactors.filter (fun p => 8 < p), missingFactor n j V p

theorem missing_pos (n j : ℕ) (V : Field) : 0 < missing n j V := by
  apply prod_pos
  intro p hp
  have hh := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  exact pow_pos (pow_pos hh.pos _) _

theorem missing_spec {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (V : Field) {p t : ℕ} (hp : p.Prime) (hp8 : 8 < p) (ht : t < 8)
    (hd : top n 8 p ∣ n-t) (he : 0 < depth n 8 p) :
    ∃ r ≤ depth n 8 p, hits V n j p t (j % top n 8 p) (depth n 8 p) r ∧
      (p^(depth n 8 p-r))^(orders t / 3) ∣ missing n j V := by
  obtain ⟨heq,_,hc⟩ := LiftDigit.label_of_top hij hj hbad hp hp8 ht hd he
  have hm : p ∈ (n.choose 8).primeFactors.filter (fun p => 8 < p) :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hc,Nat.choose_ne_zero (by omega)⟩,hp8⟩
  refine ⟨taken V n j p t (j % top n 8 p) (depth n 8 p), Nat.findGreatest_le _, ?_, ?_⟩
  · exact Nat.findGreatest_spec (Nat.zero_le _) (Or.inl rfl)
  rw [← heq]
  exact dvd_prod_of_mem (missingFactor n j V) hm

theorem missing_one {n j : ℕ} {V : Field}
    (h : ∀ p ∈ (n.choose 8).primeFactors.filter (fun p => 8 < p),
      hits V n j p (slot n p) (j % top n 8 p) (depth n 8 p) (depth n 8 p)) :
    missing n j V = 1 := by
  apply prod_eq_one
  intro p hp
  simp only [missingFactor, taken, Nat.findGreatest_eq (h p hp), Nat.sub_self, pow_zero, one_pow]

end Erdos699.Peaks.Eight.Quint.Pencil
