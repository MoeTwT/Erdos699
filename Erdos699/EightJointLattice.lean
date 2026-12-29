module

public import Erdos699.EightJointBand

/-!
# A primitive lattice of digits on every exceptional row

The eight offsets supply the origin and a point on the first row.
For the axis that vanishes at that point, five factors cannot carry
all the available prime powers. Some pair among 2,3 or 4,5 or 6,7
is therefore present in its entirety. This produces a determinant of
one and rules out every proper affine congruence on the digit set.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm
open Finset Slots PairMass SplitSieve

set_option Elab.async false
set_option maxHeartbeats 1600000

variable {n j x : ℕ}

theorem consecutive (h : Fails n j) (hx : Allowed n x) (hx' : 8 ≤ x) :
    ∃ p ∈ primes n, ∃ q ∈ primes n, 2 ≤ x%p ∧ x%q = x%p+1 := by
  classical
  by_contra hs
  let f := fun a : ℕ => if ∃ p ∈ primes n, x%p = a then a else a+1
  let S : Finset ℕ := {0,1,f 2,f 4,f 6}
  have small (a : ℕ) : f a ≤ a+1 := by unfold f; split <;> omega
  have step (p : ℕ) (hp : p ∈ primes n) (a : ℕ) (ha : 2 ≤ a)
      (he : x%p = a ∨ x%p = a+1) : x%p = f a := by
    unfold f
    split
    next hr =>
      obtain ⟨q,hq,hq'⟩ := hr
      exact he.resolve_right fun hu => hs ⟨q,hq,p,hp,by omega,by omega⟩
    next hr => exact he.resolve_left fun hu => hr ⟨p,hp,hu⟩
  have memS (p : ℕ) (hp : p ∈ primes n) : x%p ∈ S := by
    have ht := ((hx.2 p hp).1).trans_lt (point h.1 h.2.1 h.2.2 hp).1
    simp only [S,mem_insert,mem_singleton]
    by_cases h2 : x%p ≤ 1
    · omega
    by_cases h4 : x%p ≤ 3
    · exact .inr (.inr (.inl (step p hp 2 le_rfl (by omega))))
    by_cases h6 : x%p ≤ 5
    · exact .inr (.inr (.inr (.inl (step p hp 4 (by decide) (by omega)))))
    exact .inr (.inr (.inr (.inr (step p hp 6 (by decide) (by omega)))))
  have hpos : 0 < ∏ i ∈ S, (x-i) := by
    apply prod_pos
    intro i hi
    simp only [S,mem_insert,mem_singleton] at hi
    have := small 2
    have := small 4
    have := small 6
    omega
  have hd : (∏ p ∈ primes n, top n 8 p) ∣ ∏ i ∈ S, (x-i) :=
    all_dvd fun p hp => ((hx.2 p hp).2).trans (dvd_prod_of_mem (fun i => x-i) (memS p hp))
  have hc : S.card ≤ 5 := by
    unfold S
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))))))
  exact (PairMass.high h.1 h.2.1 h.2.2).not_ge
    ((Nat.le_of_dvd hpos hd).trans ((prod_le_pow_card S (fun i => x-i) x
      (fun i _ => Nat.sub_le _ _)).trans ((Nat.pow_le_pow_right (by omega) hc).trans
        (Nat.pow_le_pow_left (by have := hx.1; omega) _))))

def off (n p : ℕ) : ℤ := (n%p:ℕ)

theorem unit_det (h : Fails n j) :
    ∃ p ∈ primes n, ∃ q ∈ primes n, ∃ r ∈ primes n,
      off n p = 1 ∧ 2 ≤ off n q ∧ 2 ≤ off n r ∧
      (off j r - off j q) - off j p * (off n r - off n q) = 1 := by
  obtain ⟨p,hp,hp8,_,ht,hd,_,hr⟩ := interval_support h.1 h.2.1 h.2.2 (t:=1) (by decide)
  have hj := h.1
  have hj' := h.2.1
  have hm : p ∈ primes n := mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,Nat.choose_ne_zero (by omega)⟩,hp8⟩
  refine ⟨p,hm,?_⟩
  rcases Nat.eq_zero_or_pos (j%p) with hz|hz
  · obtain ⟨q,hq,r,hr',ha,hb⟩ := consecutive h (both h).1 hj.le
    have := ((both h).1.2 q hq).1
    have := ((both h).1.2 r hr').1
    refine ⟨q,hq,r,hr',?_⟩
    simp only [off,hz,Nat.cast_zero,zero_mul]
    omega
  · obtain ⟨q,hq,r,hr',ha,hb⟩ := consecutive h (both h).2 (by omega)
    have := (point h.1 hj' h.2.2 hq).2.1
    have := (point h.1 hj' h.2.2 hr').2.1
    refine ⟨r,hr',q,hq,?_⟩
    simp only [off,show j%p = 1 by omega,Nat.cast_one,one_mul]
    omega

/-- No proper affine congruence contains all the digit points. -/
theorem saturated (h : Fails n j) {a b c m : ℤ}
    (hc : ∀ p ∈ primes n, m ∣ a*off n p + b*off j p + c) :
    m ∣ a ∧ m ∣ b ∧ m ∣ c := by
  obtain ⟨u,hu,h8,_,ht,hd,_,hr⟩ := interval_support h.1 h.2.1 h.2.2 (t:=0) (by decide)
  have hj := h.1
  have hj' := h.2.1
  have hm : u ∈ primes n := mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hu,hd,Nat.choose_ne_zero (by omega)⟩,h8⟩
  have cd : m ∣ c := by simpa [off,ht,show j%u = 0 by omega] using hc u hm
  obtain ⟨p,hp,q,hq,r,hR,h1,_,_,he⟩ := unit_det h
  have hd1 := dvd_sub (hc p hp) cd
  rw [h1,mul_one,add_sub_cancel_right] at hd1
  have bd : m ∣ b := by
    have h2 := dvd_sub (dvd_sub (hc r hR) (hc q hq))
      (dvd_mul_of_dvd_left hd1 (off n r - off n q))
    convert h2 using 1
    calc
      b = b * ((off j r-off j q) - off j p*(off n r-off n q)) := by rw [he,mul_one]
      _ = _ := by ring
  exact ⟨(dvd_add_left (dvd_mul_of_dvd_left bd (off j p))).mp hd1,bd,cd⟩

end Erdos699.Peaks.Eight.JointForm
