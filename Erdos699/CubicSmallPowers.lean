module

public import Erdos699.CubicU568Powers
import all Erdos699.CubicU568Powers

/-!
# Square obstructions for dyadic multiples of three discriminants

Each pair in a plan gives the next prime and the factor by which to lift the
period of the exponent. We reuse the square test for discriminant 568, with
the modulus and primes supplied by each plan. A certificate verifies all
periods, divisibilities and primality tests and ends with the empty list.
-/

@[expose] public section
namespace Erdos699I3.Hessian

namespace PowerSieve

open Mathlib.Tactic.Primality (powMod)
open U568.Dyadic (Plan period stage run check_reduced)

private def valid (M r : ℕ) : Plan → Bool
  | [] => true
  | (m,u)::l => decide (m.Prime ∧ m%2=1 ∧ m ∣ M ∧ 0<u ∧
      powMod 4 (r*u) m=1%m) && valid M (r*u) l

private theorem run_sound {A B r k M : ℕ} {p : ℤ} (h : p^2 ≡ (A:ℤ)+B*(4:ℤ)^k [ZMOD (M:ℤ)])
    (s : Plan) {l : List ℕ} (hr : 0<r) (hl : k%r ∈ l) (hv : valid M r s = true) :
    k % period r s ∈ run A B r l s := by
  induction s generalizing r l with
  | nil => exact hl
  | cons x s ih =>
    obtain ⟨m,u⟩ := x
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨hm,ho,hd,hu,hc⟩,hs⟩ := hv
    apply ih (r:=r*u) (l:=stage A B r m u l) (Nat.mul_pos hr hu) _ hs
    refine List.mem_filter.mpr ⟨?_,check_reduced hm ho hc (h.of_dvd (by exact_mod_cast hd))⟩
    refine List.mem_flatMap.mpr ⟨k%r,hl,List.mem_map.mpr ⟨(k%(r*u))/r,?_,?_⟩⟩
    · apply List.mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul hr,Nat.mul_comm u r]
      exact Nat.mod_lt k (Nat.mul_pos hr hu)
    · have hh := Nat.mod_add_div (k%(r*u)) r
      rw [Nat.mod_mod_of_dvd k (dvd_mul_right _ _)] at hh
      exact hh

private theorem obstruct {p : ℤ} {k : ℕ} (A B M : ℕ) (s : Plan)
    (h : p^2 ≡ (A:ℤ)+B*(4:ℤ)^k [ZMOD (M:ℤ)])
    (hv : valid M 1 s = true) (hs : run A B 1 [0] s = []) : False := by
  have hh := run_sound h s (l:=[0]) (by decide) (by simp [Nat.mod_one]) hv
  rw [hs] at hh
  exact List.not_mem_nil hh

end PowerSieve

namespace U316.Dyadic

def modulus : ℕ := 11*17*19*29*31*41*43*73*181*211*37

set_option maxHeartbeats 1200000 in
theorem first {p : ℤ} {k : ℕ}
    (h : p^2 ≡ 62795070446586916 + 949490256*(4:ℤ)^k [ZMOD (modulus:ℤ)]) : False := by
  exact PowerSieve.obstruct 62795070446586916 949490256 (modulus)
    [(31,5),(19,9),(73,1),(37,2),(181,1)] h (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1200000 in
theorem second {p : ℤ} {k : ℕ}
    (h : p^2 ≡ 44535349156 + 8467536*(4:ℤ)^k [ZMOD (modulus:ℤ)]) : False := by
  exact PowerSieve.obstruct 44535349156 8467536 (modulus)
    [(17,4),(41,5),(31,1),(43,7),(211,3),(19,3),(37,1)] h (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1200000 in
theorem third {p : ℤ} {k : ℕ}
    (h : p^2 ≡ 17123044 + 640848*(4:ℤ)^k [ZMOD (modulus:ℤ)]) : False := by
  exact PowerSieve.obstruct 17123044 640848 (modulus)
    [(43,7),(29,2),(11,5),(31,1),(41,1)] h (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1200000 in
theorem fourth {p : ℤ} {k : ℕ}
    (h : p^2 ≡ 32206464905476 + 76450512*(4:ℤ)^k [ZMOD (modulus:ℤ)]) : False := by
  exact PowerSieve.obstruct 32206464905476 76450512 (modulus)
    [(73,9),(19,1),(37,2)] h (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1200000 in
theorem fifth {p : ℤ} {k : ℕ}
    (h : p^2 ≡ 150258564 + 1581264*(4:ℤ)^k [ZMOD (modulus:ℤ)]) : False := by
  exact PowerSieve.obstruct 150258564 1581264 (modulus)
    [(11,5),(41,2),(73,9),(181,1)] h (by decide +kernel) (by decide +kernel)

end U316.Dyadic

namespace Units.Dyadic

def modulus (s : Bool) : ℕ := if s then 11*61*19*97*17*181 else 7*37*241*109

set_option maxHeartbeats 1200000 in
theorem first {p : ℤ} {k : ℕ}
    (h : p^2 ≡ 198190084 + 2113212*(4:ℤ)^k [ZMOD (modulus false:ℤ)]) : False := by
  exact PowerSieve.obstruct 198190084 2113212 (modulus false)
    [(7,3),(241,4),(37,3),(109,1)] h (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1200000 in
theorem second {p : ℤ} {k : ℕ}
    (h : p^2 ≡ 3099594276 + 2530908*(4:ℤ)^k [ZMOD (modulus false:ℤ)]) : False := by
  exact PowerSieve.obstruct 3099594276 2530908 (modulus false)
    [(7,3),(241,4),(37,3),(109,1)] h (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1200000 in
theorem third {p : ℤ} {k : ℕ}
    (h : p^2 ≡ 1688216870596 + 48361404*(4:ℤ)^k [ZMOD (modulus true:ℤ)]) : False := by
  exact PowerSieve.obstruct 1688216870596 48361404 (modulus true)
    [(17,4),(11,5),(61,3),(97,2),(19,3),(181,1)] h (by decide +kernel) (by decide +kernel)

end Units.Dyadic

end Erdos699I3.Hessian
