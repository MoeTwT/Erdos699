module

public import Mathlib

/-!
# Two square obstructions for the remaining powers of four

Each refinement lifts every surviving class of k to a multiple of the
previous period. The validity check proves 4 has period dividing the new
period at the new prime. The square test uses the necessary condition
w^((m+1)/2) = w modulo an odd prime m, including the zero residue.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U568.Dyadic

def modulus : ℕ := 5*11*17*29*41*61*127*379*541*577*631*2521*8641*12097*3457

open Mathlib.Tactic.Primality (powMod powMod_def)

private def possible (m w : ℕ) : Bool :=
  decide (powMod (w%m) ((m+1)/2) m=w%m)

private theorem possible_of_square {m w : ℕ} {p : ℤ} (hm : m.Prime) (ho : m%2=1)
    (h : p^2 ≡ (w:ℤ) [ZMOD (m:ℤ)]) : possible m w = true := by
  have hh : (w:ℤ)^((m+1)/2) ≡ w [ZMOD (m:ℤ)] := by
    apply (h.symm.pow _).trans
    rw [← pow_mul,show 2*((m+1)/2)=m+1 by omega,pow_succ]
    exact ((Int.ModEq.pow_prime_eq_self hm p).mul_right p).trans (by rw [← sq]; exact h)
  rw [← Nat.cast_pow] at hh
  unfold possible
  apply decide_eq_true
  rw [powMod_def,← Nat.pow_mod]
  exact Int.natCast_modEq_iff.mp hh

private theorem reduce_power {m r : ℕ} (h : powMod 4 r m = 1%m) (k : ℕ) :
    (4:ℤ)^k ≡ (4:ℤ)^(k%r) [ZMOD (m:ℤ)] := by
  rw [powMod_def] at h
  have h4 : (4:ℤ)^r ≡ 1 [ZMOD (m:ℤ)] := by
    exact_mod_cast (Int.natCast_modEq_iff.mpr (show 4^r ≡ 1 [MOD m] from h))
  have hp := (h4.pow (k/r)).mul_left ((4:ℤ)^(k%r))
  rwa [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at hp

private theorem check_reduced {A B m r k : ℕ} {p : ℤ} (hm : m.Prime)
    (ho : m%2=1) (hr : powMod 4 r m = 1%m)
    (h : p^2 ≡ (A:ℤ)+B*(4:ℤ)^k [ZMOD (m:ℤ)]) :
    possible m (A+B*powMod 4 (k%r) m) = true := by
  apply possible_of_square (p:=p) hm ho
  rw [powMod_def]
  push_cast
  have hc := (reduce_power hr k).trans (Int.mod_modEq _ _).symm
  exact h.trans ((hc.mul_left B).add_left A)

private def primes : List ℕ :=
  [5,11,17,29,41,61,127,379,541,577,631,2521,8641,12097,3457]

set_option maxHeartbeats 1200000 in
private theorem prime_mem {m : ℕ} (h : m ∈ primes) : m.Prime := by
  simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

private abbrev Plan := List (ℕ × ℕ)

private def period (r : ℕ) : Plan → ℕ
  | [] => r
  | (_,u)::l => period (r*u) l

private def valid (r : ℕ) : Plan → Bool
  | [] => true
  | (m,u)::l => decide (m ∈ primes ∧ m%2=1 ∧ m ∣ modulus ∧ 0<u ∧
      powMod 4 (r*u) m=1%m) && valid (r*u) l

private def stage (A B r m u : ℕ) (l : List ℕ) : List ℕ :=
  (l.flatMap fun x => (List.range u).map fun i => x+r*i).filter
    (fun t => possible m (A+B*powMod 4 t m))

private def run (A B r : ℕ) (l : List ℕ) : Plan → List ℕ
  | [] => l
  | (m,u)::s => run A B (r*u) (stage A B r m u l) s

private theorem run_sound {A B r k : ℕ} {p : ℤ} (h : p^2 ≡ (A:ℤ)+B*(4:ℤ)^k [ZMOD (modulus:ℤ)])
    (s : Plan) {l : List ℕ} (hr : 0<r) (hl : k%r ∈ l) (hv : valid r s = true) :
    k % period r s ∈ run A B r l s := by
  induction s generalizing r l with
  | nil => exact hl
  | cons x s ih =>
    obtain ⟨m,u⟩ := x
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨hm,ho,hd,hu,hc⟩,hs⟩ := hv
    apply ih (r:=r*u) (l:=stage A B r m u l) (Nat.mul_pos hr hu) _ hs
    refine List.mem_filter.mpr ⟨?_,check_reduced (prime_mem hm) ho hc (h.of_dvd (by exact_mod_cast hd))⟩
    refine List.mem_flatMap.mpr ⟨k%r,hl,List.mem_map.mpr ⟨(k%(r*u))/r,?_,?_⟩⟩
    · apply List.mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul hr,Nat.mul_comm u r]
      exact Nat.mod_lt k (Nat.mul_pos hr hu)
    · have hh := Nat.mod_add_div (k%(r*u)) r
      rw [Nat.mod_mod_of_dvd k (dvd_mul_right _ _)] at hh
      exact hh

private def steps₁ : Plan :=
  [(5,2),(11,5),(17,2),(29,7),(41,1),(61,3),(379,9),(541,1),(577,2),(631,1),(2521,1)]

private def steps₂ : Plan :=
  [(29,14),(41,5),(61,3),(127,1),(379,9),(541,1),(577,4),(631,1),(2521,1),
    (8641,2),(12097,1),(3457,2)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem valid₁ : valid 1 steps₁ = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem valid₂ : valid 1 steps₂ = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem stop₁ : run 7946500478777316 859204512 1 [0] steps₁ = [] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem stop₂ : run 454968900 3823776 1 [0] steps₂ = [23773] := by decide +kernel

/-- The first direction has no square for any exponent k. -/
theorem first {p : ℤ} {k : ℕ}
    (h : p^2 ≡ 7946500478777316 + 859204512*(4:ℤ)^k [ZMOD (modulus:ℤ)]) : False := by
  have hh := run_sound (A:=7946500478777316) (B:=859204512) (k:=k) (p:=p)
    h steps₁ (l:=[0]) (by decide) (by simp [Nat.mod_one]) valid₁
  rw [stop₁] at hh
  exact List.not_mem_nil hh

/-- The only surviving class in the second direction is incompatible
with each of the three scalings at 811. -/
theorem second {p s : ℤ} {k : ℕ} (hs : s=1 ∨ s=130 ∨ s=680)
    (h : p^2 ≡ 454968900 + 3823776*(4:ℤ)^k [ZMOD (modulus:ℤ)])
    (h' : p^2 ≡ 454968900 + 3823776*s*(4:ℤ)^k [ZMOD 811]) : False := by
  have hh := run_sound (A:=454968900) (B:=3823776) (k:=k) (p:=p)
    h steps₂ (l:=[0]) (by decide) (by simp [Nat.mod_one]) valid₂
  rw [stop₂,List.mem_singleton] at hh
  have hk : k%135=13 := by
    change k%30240=23773 at hh
    omega
  have hu := reduce_power (m:=811) (r:=135) (by decide +kernel) k
  rw [hk] at hu
  have hf := h'.trans ((hu.mul_left (3823776*s)).add_left 454968900)
  have h811 : Nat.Prime 811 := by norm_num
  rcases hs with rfl|rfl|rfl
  · have hc := possible_of_square (m:=811) (w:=454968900+3823776*1*4^13)
      (p:=p) h811 (by decide) (by push_cast; exact hf)
    exact (by decide +kernel : possible 811 (454968900+3823776*1*4^13) ≠ true) hc
  · have hc := possible_of_square (m:=811) (w:=454968900+3823776*130*4^13)
      (p:=p) h811 (by decide) (by push_cast; exact hf)
    exact (by decide +kernel : possible 811 (454968900+3823776*130*4^13) ≠ true) hc
  · have hc := possible_of_square (m:=811) (w:=454968900+3823776*680*4^13)
      (p:=p) h811 (by decide) (by push_cast; exact hf)
    exact (by decide +kernel : possible 811 (454968900+3823776*680*4^13) ≠ true) hc

end Erdos699I3.Hessian.U568.Dyadic
