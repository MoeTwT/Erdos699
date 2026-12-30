module

public import Erdos699.EightLiftWeight
public import Mathlib.Data.Nat.Find
import all Erdos699.EightExactRowProduct

/-! # The least simultaneous supplement for the three directions

At every large prime take the largest usable block, capped by the
original depth. The remaining powers are pairwise coprime across
primes. Their product divides every possible supplement.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.LiftDigit
open Finset Slots Residual
set_option Elab.async false
set_option maxHeartbeats 2200000

local instance extraDecidable (n j p t s e r : ℕ) : Decidable (extra n j p t s e r) := by
  unfold extra
  infer_instance

def shortfall (n j p t s e k : ℕ) :=
  (p^(e - Nat.findGreatest (extra n j p t s e) e))^k

theorem covered_iff_shortfall {n j Z p t s e k : ℕ} (hs : j % p^e = s) :
    covered n j Z p t s e k ↔ shortfall n j p t s e k ∣ Z := by
  constructor
  · rintro ⟨r,hr,hg,hd⟩
    have hl := Nat.le_findGreatest (P:=extra n j p t s e) hr hg
    exact (pow_dvd_pow_of_dvd (pow_dvd_pow p (Nat.sub_le_sub_left hl e)) k).trans hd
  intro hd
  have hz : extra n j p t s e 0 := Or.inl (by rw [Nat.add_zero,← hs]; exact Nat.dvd_sub_mod _)
  exact ⟨Nat.findGreatest (extra n j p t s e) e,Nat.findGreatest_le _,
    Nat.findGreatest_spec (Nat.zero_le _) hz,hd⟩

def deficitFactor (n j : ℕ) (a b w : ℕ → ℕ) (p : ℕ) :=
  let t := slot n p
  let s := j % top n 8 p
  shortfall n j p t s (depth n 8 p) (bonus a b w t s)

def deficit (n j : ℕ) (a b w : ℕ → ℕ) :=
  ∏ p ∈ (n.choose 8).primeFactors.filter (fun p => 8 < p), deficitFactor n j a b w p

theorem deficit_pos (n j : ℕ) (a b w : ℕ → ℕ) : 0 < deficit n j a b w := by
  apply prod_pos
  intro p hp
  have hh := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  exact pow_pos (pow_pos hh.pos _) _

variable {n j Z : ℕ} {a b w : ℕ → ℕ}

theorem deficit_dvd (h : funded n j Z a b w) : deficit n j a b w ∣ Z := by
  unfold deficit
  apply RowProduct.combine
  · intro p hp q hq hne
    have hc := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)).mpr hne
    exact (hc.pow _ _).pow _ _
  intro p hmem
  obtain ⟨hp',h8⟩ := mem_filter.mp hmem
  obtain ⟨hp,hd,hz⟩ := Nat.mem_primeFactors.mp hp'
  have hn : 8 < n := by
    rcases lt_trichotomy n 8 with hlt|heq|hgt
    · exact (hz (Nat.choose_eq_zero_of_lt hlt)).elim
    · rw [heq,Nat.choose_self] at hd
      exact (hp.not_dvd_one hd).elim
    exact hgt
  have he : 0 < depth n 8 p :=
    ((hp.dvd_iff_one_le_factorization hz).mp hd).trans (short_valuation hn hp)
  exact (covered_iff_shortfall (show j % p^depth n 8 p = j % top n 8 p from rfl)).mp
    (h p (slot n p) hp h8 (slot_lt n p) (slot_dvd n p) he)

variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
include hij hj hbad

theorem funded_iff_deficit_dvd : funded n j Z a b w ↔ deficit n j a b w ∣ Z := by
  refine ⟨deficit_dvd,?_⟩
  intro h p t hp hp8 ht hd he
  obtain ⟨hlabel,_,hchoose⟩ := label_of_top hij hj hbad hp hp8 ht hd he
  have hm : p ∈ (n.choose 8).primeFactors.filter (fun p => 8 < p) :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hchoose,Nat.choose_ne_zero (by omega)⟩,hp8⟩
  apply (covered_iff_shortfall (show j % p^depth n 8 p = j % top n 8 p from rfl)).mpr
  rw [← hlabel]
  exact (dvd_prod_of_mem (deficitFactor n j a b w) hm).trans h

theorem deficit_funded (a b w : ℕ → ℕ) :
    funded n j (deficit n j a b w) a b w :=
  (funded_iff_deficit_dvd hij hj hbad).mpr (dvd_refl _)

end Erdos699.Peaks.Eight.LiftDigit
