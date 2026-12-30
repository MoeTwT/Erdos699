module

public import Erdos699.EightPascalAxes
public import Erdos699.EightPascalSeed5102
public import Erdos699.EightSoloPrimeShift

/-! # Coverage by the two initial segments on the terminal row

A large prime power of the falling factorial selects a grid point
(s,t-s), where t < 8. A cut (a,8-a) must cover this point on at
least one axis. The aligned factors on the two axes therefore cover
every such prime power, at every cut.
-/

@[expose] public section
namespace Erdos699.PascalBlock
open Finset Peaks Peaks.Slots Peaks.Eight Peaks.Eight.Residual
set_option Elab.async false
set_option maxHeartbeats 2200000

def front8 (n j a : ℕ) := axisFront n j a * axisFront n (n-j) (8-a)
def rest8 (n j a : ℕ) := axisRest n j a * axisRest n (n-j) (8-a)

private theorem at_axis {n x a p e s t : ℕ} (hp : p.Prime) (hp8 : 8 < p)
    (hst : s ≤ t) (ht : t < 8) (ha : s < a) (hn : p^e ∣ n-t) (hx : p^e ∣ x-s) :
    p^e ∣ axisFront n x a := by
  refine dvd_trans ?_ (dvd_prod_of_mem (fun u => Aligned.part n x u) (mem_range.mpr ha))
  apply Nat.dvd_gcd
  · have hc : p.Coprime (Nat.gcd (x-s) (210^n)) := by
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      have h' := hp.dvd_of_dvd_pow (h.trans (Nat.gcd_dvd_right _ _))
      rw [show 210 = 2*3*5*7 by decide, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul] at h'
      rcases h' with ((h|h)|h)|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
    apply (hc.pow_left _).dvd_of_dvd_mul_right
    rw [stripped, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
    exact hx
  rw [Nat.descFactorial_eq_prod_range]
  refine dvd_trans ?_ (dvd_prod_of_mem (fun u => n-s-u) (mem_range.mpr (by omega : t-s < 8-s)))
  rw [Nat.sub_sub, Nat.add_sub_of_le hst]
  exact hn

variable {n j a : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)

include hij hj

theorem front8_pos (ha : a ≤ 8) : 0 < front8 n j a := by
  apply Nat.mul_pos <;> apply prod_pos <;> intro s hs <;>
    have := mem_range.mp hs <;> exact Aligned.part_pos (by omega)

theorem front8_large (ha : a ≤ 8) {p : ℕ} (hp : p.Prime) (hd : p ∣ front8 n j a) :
    8 ≤ p := by
  rcases hp.dvd_mul.mp hd with h|h
  · obtain ⟨s,hs,hp'⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    have := mem_range.mp hs
    exact Aligned.large_only (by omega) (by omega) hp hp'
  obtain ⟨s,hs,hp'⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  have := mem_range.mp hs
  exact Aligned.large_only (by omega) (by omega) hp hp'

include hbad

theorem front8_covers (a : ℕ) {p e : ℕ} (hp : p.Prime) (hp8 : 8 < p)
    (hd : p^e ∣ n.descFactorial 8) : p^e ∣ front8 n j a := by
  by_cases hz : e = 0
  · simp [hz]
  have hf : p.Coprime (Nat.factorial 8) :=
    hp.coprime_iff_not_dvd.mpr (by rw [hp.dvd_factorial]; omega)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hd
  have hc := (hf.pow_left e).dvd_of_dvd_mul_left hd
  obtain ⟨t,ht,hnt⟩ := SoloPrime.choose_slot (by decide : 0 < 8) (by omega : 8 < n) hp hc
  have hpe := hp8.trans_le (Nat.le_self_pow hz p)
  have hm : n % p^e = t := Eq.trans
    ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hnt).symm (Nat.mod_eq_of_lt (by omega))
  have hs : j % p^e ≤ t := by
    by_contra! h
    exact hbad ⟨p,hp,hp8.le,Nat.dvd_gcd ((dvd_pow_self p hz).trans hc)
      (E699B3.dvd_choose_of_digit hp (by omega) (Nat.pos_of_ne_zero hz) (hm.trans_lt h))⟩
  by_cases h : j % p^e < a
  · exact dvd_mul_of_dvd_left (at_axis hp hp8 hs ht h hnt (Nat.dvd_sub_mod j)) _
  have hxy : p^e ∣ n-j-(t-j%p^e) := by
    rw [show n-j-(t-j%p^e) = n-t-(j-j%p^e) by omega]
    exact Nat.dvd_sub hnt (Nat.dvd_sub_mod j)
  exact dvd_mul_of_dvd_right
    (at_axis hp hp8 (Nat.sub_le _ _) ht (by omega : t-j%p^e < 8-a) hnt hxy) _

include hr

theorem stock_order {p : ℕ} (hp : p ∈ indices 8) :
    (720 * mass n 8).factorization p = (n.descFactorial 8).factorization p := by
  rw [small_desc_order5102 hij hj hbad hr hp,
    Nat.factorization_mul (by decide) (mass_pos n 8).ne', add_apply]
  unfold mass top
  rw [E699Whole.prime_product_factorization (indices 8) (fun _ h => (mem_filter.mp h).2),
    ite_eq_left hp]

theorem stock_dvd_desc : 720 * mass n 8 ∣ n.descFactorial 8 := by
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero (by decide) (mass_pos n 8).ne')
    (Nat.descFactorial_pos.mpr (by omega : 8 ≤ n)).ne').mp
  intro p
  by_cases h : p ∈ indices 8
  · exact le_of_eq (stock_order hij hj hbad hr h)
  have h7 : ¬p ∣ 720 ∨ ¬p.Prime := by
    by_cases hp : p.Prime
    · exact Or.inl fun hd => h (mem_filter.mpr ⟨mem_range.mpr (by
        have := hp.dvd_factorial.mp (show p ∣ Nat.factorial 6 from hd)
        omega), hp⟩)
    exact Or.inr hp
  have h0 : (720:ℕ).factorization p = 0 := h7.elim Nat.factorization_eq_zero_of_not_dvd
    (Nat.factorization_eq_zero_of_not_prime _)
  rw [Nat.factorization_mul (by decide) (mass_pos n 8).ne', add_apply, h0]
  unfold mass top
  rw [E699Whole.prime_product_factorization (indices 8) (fun _ h => (mem_filter.mp h).2),
    ite_eq_right h]
  exact Nat.zero_le _

theorem desc_dvd_front (a : ℕ) :
    n.descFactorial 8 ∣ front8 n j a * (720 * mass n 8) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp he
  by_cases h : 8 < p
  · exact dvd_mul_of_dvd_left (front8_covers hij hj hbad a hp h he) _
  have h8 : p ≠ 8 := by rintro rfl; exact absurd hp (by decide)
  have hi : p ∈ indices 8 := mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
  apply dvd_mul_of_dvd_right
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) (mass_pos n 8).ne'),
    stock_order hij hj hbad hr hi]
  exact (hp.pow_dvd_iff_le_factorization (Nat.descFactorial_pos.mpr (by omega : 8 ≤ n)).ne').mp he

end Erdos699.PascalBlock
