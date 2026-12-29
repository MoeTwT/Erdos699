module

public import Erdos699.EightResidualSlots
public import Erdos699.EightTwelveFactors
public import Erdos699.NinePairBounds
public import Erdos699.NineEnvelope

/-!
# Large grid divisors except at a peak of height above 0.910080

The early two-prime bounds ensure that at most one prime can exceed
this threshold. On every other row, removing the peak and the factor
420 leaves a product of at most eight grid gcds.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.GridSupport
open Finset Slots Nine Residual

set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1000000000

private theorem pair_table :
    ∀ p ∈ indices 8, ∀ q ∈ indices 8, p ≠ q →
    ∃ e ∈ Envelope.baseEdges ++ PairBounds.edges,
      ((e.1 = p ∧ e.2.1 = q) ∨ (e.1 = q ∧ e.2.1 = p)) ∧
        e.2.2.1 ≤ 910080 ∧ e.2.2.2 ≤ 910080 := by
  decide +kernel

theorem cap_pair {n p q : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n)
    (hp : p ∈ indices 8) (hq : q ∈ indices 8) (hne : p ≠ q) :
    Fourteen.level 1000000 n p ≤ 910080 ∨ Fourteen.level 1000000 n q ≤ 910080 := by
  obtain ⟨e,he,hpq,h1,h2⟩ := pair_table p hp q hq hne
  have hh : Fourteen.holds n e := by
    rcases List.mem_append.mp he with h|h
    · exact Envelope.verified hn hn14 _ h
    exact PairBounds.verified hn hn14 _ h
  have h : Fourteen.level 1000000 n e.1 ≤ 910080 ∨ Fourteen.level 1000000 n e.2.1 ≤ 910080 :=
    hh.imp (fun hl => hl.trans h1) (fun hr => hr.trans h2)
  rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  exact h.symm

def visible (n j t : ℕ) : Prop :=
  ∃ s : ℕ, s ≤ t ∧ n^11239 < (Nat.gcd (n-t) (j-s))^1000000

private theorem row_product {n j t P : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hp : ∀ p ∈ indices 8, slot n p = t → top n 8 p ∣ P) :
    n-t ∣ 420*P*∏ s ∈ range (t+1), Nat.gcd (n-t) (j-s) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hpr hd
  by_cases he : e = 0
  · simp [he]
  have hpow : p^e ∣ top n 8 p := pow_dvd_pow _
    (((hpr.pow_dvd_iff_le_factorization (by omega : n-t ≠ 0)).mp hd).trans
      (le_sup (f:=fun r => (n-r).factorization p) (mem_range.mpr ht)))
  by_cases hsmall : p^e < 8
  · have hf : ∀ k ∈ range 8, 0 < k → k ∣ 420 := by decide +kernel
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (hf _ (mem_range.mpr hsmall) (pow_pos hpr.pos e)) _) _
  have hm : n % p^e = t := Eq.trans
    ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hd).symm (Nat.mod_eq_of_lt (by omega))
  rcases lt_or_ge p 8 with h8|h8
  · have hi : p ∈ indices 8 := mem_filter.mpr ⟨mem_range.mpr h8,hpr⟩
    have hs := slot_lt n p
    have hm' : n % p^e = slot n p := Eq.trans
      ((Nat.modEq_iff_dvd' (by omega : slot n p ≤ n)).mpr (hpow.trans (slot_dvd n p))).symm
      (Nat.mod_eq_of_lt (by omega))
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (hpow.trans (hp p hi (hm'.symm.trans hm))) _) _
  have hp8 : 8 < p := lt_of_le_of_ne h8 (by rintro rfl; exact absurd hpr (by decide))
  have hpe := hp8.trans_le (Nat.le_self_pow he p)
  have hsj : j % p^e ≤ t := by
    by_contra! h
    have h8d : p ∣ n.choose 8 := E699B3.dvd_choose_of_digit hpr (by omega) (Nat.pos_of_ne_zero he)
      (by rw [hm,Nat.mod_eq_of_lt hpe]; exact ht)
    exact hbad ⟨p,hpr,h8,Nat.dvd_gcd h8d (E699B3.dvd_choose_of_digit hpr
      (by omega) (Nat.pos_of_ne_zero he) (hm.trans_lt h))⟩
  exact dvd_mul_of_dvd_right ((Nat.dvd_gcd hd (Nat.dvd_sub_mod j)).trans
    (dvd_prod_of_mem (fun s => Nat.gcd (n-t) (j-s))
      (mem_range.mpr (Nat.lt_succ_of_le hsj)))) _

private theorem scale_bound {a x n b d k r : ℕ} (ha : 0 < a) (hx : x ≤ a^b)
    (hn : a^k ≤ n) (he : b*d ≤ k*r) : x^d ≤ n^r := by
  refine (Nat.pow_le_pow_left hx _).trans ?_
  refine le_trans ?_ (Nat.pow_le_pow_left hn r)
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right ha he

private theorem power_budget {n P Z : ℕ} (hn : 1 < n) (hb : 2^100000000 ≤ n)
    (hp : P^1000000 ≤ n^910080) (hZ : Z^1000000 ≤ n^(11239*8))
    (h : n ≤ 840*P*Z) : False := by
  have hc : 840^1000000 ≤ n := (scale_bound (by decide : 0 < 2)
    (by decide : 840 ≤ 2^10) hb (by decide : 10*1000000 ≤ 100000000*1)).trans_eq (pow_one n)
  have he := Nat.pow_le_pow_left h 1000000
  rw [mul_pow,mul_pow] at he
  have hh := he.trans (Nat.mul_le_mul (Nat.mul_le_mul hc hp) hZ)
  rw [← pow_succ',← pow_add] at hh
  exact (Nat.pow_lt_pow_right hn (by decide : 910080+1+11239*8 < 1000000)).not_ge hh

theorem visible_of_cap {n j t P : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hP : 0 < P) (hpow : P^1000000 ≤ n^910080)
    (hp : ∀ p ∈ indices 8, slot n p = t → top n 8 p ∣ P) :
    visible n j t := by
  unfold visible
  by_contra! hv
  let g := fun s => Nat.gcd (n-t) (j-s)
  have hg : 0 < ∏ s ∈ range (t+1), g s := prod_pos fun s _ =>
    Nat.gcd_pos_of_pos_left _ (by omega)
  have hd := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 420) hP) hg)
    (row_product hij hj hbad ht hp)
  have hbd : (∏ s ∈ range (t+1), g s)^1000000 ≤ n^(11239*8) := by
    rw [← prod_pow]
    calc
      _ ≤ ∏ _s ∈ range (t+1), n^11239 := prod_le_prod fun s hs =>
        hv s (Nat.le_of_lt_succ (mem_range.mp hs))
      _ = (n^11239)^(t+1) := by rw [prod_const,card_range]
      _ ≤ _ := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ ht)
  apply power_budget (by omega : 1 < n) (large hij hj hbad) hpow hbd
  rw [show 840 = 2*420 by decide,Nat.mul_assoc,Nat.mul_assoc,← Nat.mul_assoc 420]
  omega

theorem very_large {a n j t : ℕ} (ha : 0 < a) (hn : a^100000000 ≤ n) (hv : visible n j t) :
    ∃ s : ℕ, s ≤ t ∧ a^1000000 < Nat.gcd (n-t) (j-s) := by
  obtain ⟨s,hs,hg⟩ := hv
  refine ⟨s,hs,?_⟩
  apply (Nat.pow_lt_pow_iff_left (by decide : 1000000 ≠ 0)).mp
  exact (scale_bound ha le_rfl hn (by decide : 1000000*1000000 ≤ 100000000*11239)).trans_lt hg

end Erdos699.Peaks.Eight.GridSupport
