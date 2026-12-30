module

public import Erdos699.EightBlockJoint
public import Erdos699.Nekocafe
public import Erdos699.NekoSharp

/-! # A height and diversity restriction for placement 5102 -/

@[expose] public section
namespace Erdos699.BlockSum
open Finset PascalBlock Peaks Peaks.Slots Peaks.Eight Peaks.Eight.Residual
open Peaks.Eight.Quint Peaks.Eight.Quint.Pencil
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem nekocafe_5102 {n j Q H : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
    (hQ : 1 < Q) (hmin : ∀ p ∈ (oddThird n).primeFactors, Q ≤ power (oddThird n) p)
    (hh : ∀ p ∈ (oddThird n).primeFactors, digit n p ≤ H) :
    Nat.gcd 2 (∏ x ∈ (oddThird n).primeFactors.image (digit n), x) * Q <
      2 * (oddThird n).primeFactors.card *
        H.descFactorial (((oddThird n).primeFactors.image (digit n)).card - 1) := by
  have hm : oddThird n ≠ 0 := by unfold oddThird; omega
  have ha : Nat.Coprime 2 (oddThird n) := by
    have hn : n % 8 = 5 := congrArg (fun u => u.a) hr
    apply Nat.coprime_two_left.mpr
    unfold oddThird
    exact ⟨2 * (n/8), by omega⟩
  have hp : Set.Pairwise (↑(oddThird n).primeFactors)
      (fun p q => Nat.Coprime (power (oddThird n) p) (power (oddThird n) q)) := by
    intro p h₁ q h₂ hne
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors h₁)
      (Nat.prime_of_mem_primeFactors h₂)).mpr hne)
  exact Nekocafe.nekocafe (at_least_two hij hj hbad hr)
    (Nat.prod_primeFactors_pow_factorization hm) hp ha hQ hmin
    (fun _ h => digit_eq (by omega) hr h) hh

end Erdos699.BlockSum
