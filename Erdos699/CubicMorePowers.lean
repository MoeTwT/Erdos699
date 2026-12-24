module

public import Erdos699.CubicSmallPowers
import all Erdos699.CubicSmallPowers
import all Erdos699.CubicU568Powers

/-!
# Power tests after projection for discriminants 837 and 961

At each step the exponent classes are lifted by the new period factor.
Primality is discharged separately from the modular exponentiation so the
largest prime needs no exhaustive trial division in the kernel.
-/

@[expose] public section
namespace Erdos699I3.Hessian

open Mathlib.Tactic.Primality (powMod)
open U568.Dyadic (Plan)

private theorem step {M r m u : ℕ} {s : Plan} (hm : m.Prime)
    (ht : m%2=1 ∧ m ∣ M ∧ 0<u ∧ powMod 4 (r*u) m=1%m)
    (hs : PowerSieve.valid M (r*u) s = true) :
    PowerSieve.valid M r ((m,u)::s) = true := by
  simp only [PowerSieve.valid,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨hm,ht⟩,hs⟩

namespace U837.Dyadic

def modulus : ℕ := 5*97*257

theorem first {p : ℤ} {k : ℕ}
    (h : p^2 ≡ 55481 + 21828*(4:ℤ)^k [ZMOD (modulus:ℤ)]) : False := by
  exact PowerSieve.obstruct 55481 21828 modulus
    [(5,2),(257,4),(97,3)] h (by decide +kernel) (by decide +kernel)

theorem second {p : ℤ} {k : ℕ}
    (h : p^2 ≡ 55481 + 120773*(4:ℤ)^k [ZMOD (modulus:ℤ)]) : False := by
  exact PowerSieve.obstruct 55481 120773 modulus
    [(5,2),(257,4),(97,3)] h (by decide +kernel) (by decide +kernel)

end U837.Dyadic

namespace U961.Dyadic

def modulus : ℕ := 29*61*97*109*271*281*337*433*2017*449*8641*151

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem first {p : ℤ} {k : ℕ}
    (h : p^2 ≡ 54142774596 + 39681612*(4:ℤ)^k [ZMOD (modulus:ℤ)]) : False := by
  refine PowerSieve.obstruct 54142774596 39681612 modulus
    [(29,14),(337,3),(2017,4),(97,1),(449,2),(61,5),(151,1),(281,1),(109,3),
      (433,1),(271,3),(8641,1)] h ?_ (by decide +kernel)
  repeat' (refine step (by norm_num) (by decide +kernel) ?_)
  rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem second {p : ℤ} {k : ℕ}
    (h : p^2 ≡ 1795283773924 + 88300524*(4:ℤ)^k [ZMOD (modulus:ℤ)]) : False := by
  refine PowerSieve.obstruct 1795283773924 88300524 modulus
    [(151,15),(61,2),(109,3),(433,2),(97,2),(271,3),(8641,2)] h ?_ (by decide +kernel)
  repeat' (refine step (by norm_num) (by decide +kernel) ?_)
  rfl

end U961.Dyadic
end Erdos699I3.Hessian
