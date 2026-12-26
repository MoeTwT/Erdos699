module

public import Erdos699.SevenForestWeight
public import Erdos699.SevenJetSkew
import all Erdos699.SevenForestWeight
import all Erdos699.SevenJetSkew
import all Erdos699.SevenWeightBound
import all Erdos699.SevenRamp

/-!
# Weighted comparison for arbitrary interpolation multiplicities

A single layer at 7 costs at most three bits per unit of the largest
row multiplicity. All other nonmaximal layers use at most six bits per
unit of the total multiplicity, since lcm(1,…,6) = 60 ≤ 2^6.
-/

@[expose] public section
namespace Erdos699.Seven
open Peaks Peaks.Slots Finset
namespace Jet.Skew

private theorem prime_bound_wide {M : Model} {b : ℕ} {m : ℕ → ℕ}
    (hdg : degree M.terms M.d) (hc : check M m = true) (hm : ∀ t : Fin 7, m t ≤ b)
    {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 7 ≤ q ∧ q ∣ Nat.gcd (n.choose 7) (n.choose j))
    (hF : 0 < aux M j (n-j)) (p t : ℕ) (hp : p.Prime) (hpi : 7 ≤ p)
    (ht : t < 7) (hd : top n 7 p ∣ n-t) :
    m t * depth n 7 p ≤ (aux M j (n-j)).factorization p + (7^b : ℕ).factorization p := by
  let k := depth n 7 p
  change m t * k ≤ _
  by_cases h0 : k = 0
  · simp [h0]
  have hkp : 0 < k := Nat.pos_of_ne_zero h0
  by_cases hq : 7 < p^k
  swap
  · have hl := Nat.le_self_pow hkp.ne' p
    have hp7 : p = 7 := by omega
    have hk1 : k ≤ 1 := (Nat.pow_le_pow_iff_right hp.one_lt).mp (by rw [pow_one]; omega)
    subst p
    rw [Nat.Prime.factorization_pow hp]
    exact (Nat.mul_le_mul (hm ⟨t,ht⟩) hk1).trans (by simp)
  apply le_trans _ (Nat.le_add_right _ _)
  have hr := Erdos699.Seven.residue (by omega : t ≤ n) (by omega : t < p^k) hd
  have hp1 : p ∣ n.choose 7 := E699B3.dvd_choose_of_digit hp (by omega) hkp
    (by rw [hr, Nat.mod_eq_of_lt hq]; exact ht)
  have hs : j % p^k ≤ t := by
    by_contra! h
    have hp2 := E699B3.dvd_choose_of_digit hp (by omega : j ≤ n) hkp (by omega)
    exact hbad ⟨p,hp,hpi,Nat.dvd_gcd hp1 hp2⟩
  have hs' : j%p^k + (n-j)%p^k = t := by
    have he := Nat.add_mod j (n-j) (p^k)
    rw [Nat.add_sub_of_le (by omega : j ≤ n), hr] at he
    by_cases h : j%p^k + (n-j)%p^k < p^k
    · rw [Nat.mod_eq_of_lt h] at he
      exact he.symm
    have hh := Nat.mod_lt (n-j) (by omega : 0 < p^k)
    rw [Nat.mod_eq_sub_mod (by omega : p^k ≤ j%p^k + (n-j)%p^k),
      Nat.mod_eq_of_lt (by omega : j%p^k + (n-j)%p^k - p^k < p^k)] at he
    omega
  apply (hp.pow_dvd_iff_le_factorization hF.ne').mp
  rw [Nat.mul_comm, pow_mul, ← hs']
  exact labels hdg hc hij (by omega) (hs'.trans_lt ht) (Nat.mod_mod _ _) (Nat.mod_mod _ _)

/-- The weighted numerator assembled from the explicit certificate. -/
theorem witnessWide {M : Model} {b : ℕ} {m : ℕ → ℕ} {D B n j : ℕ}
    (he : M.total = D) (hd : degree M.terms M.d) (hw : weight M.terms ≤ 2^B)
    (hp : 0 < eval M.terms 8 8) (hm : ∀ t : Fin 7, m t ≤ b)
    (hc : check M m = true) (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 7 ≤ q ∧ q ∣ Nat.gcd (n.choose 7) (n.choose j))
    (hsep : j < n-j ∨ M.diag = 0) :
    ∃ F : ℕ, 0 < F ∧ F ≤ 2^B * n^D ∧
      ∀ p t : ℕ, p.Prime → 7 ≤ p → t < 7 → top n 7 p ∣ n-t →
        m t * depth n 7 p ≤ F.factorization p + (7^b : ℕ).factorization p := by
  obtain ⟨ha,hb⟩ := size (by omega : n = j+(n-j)) hij (by omega) hsep hd hw hp
  rw [he] at hb
  exact ⟨_,ha,hb,prime_bound_wide hd hc hm hij hj hbad ha⟩

end Jet.Skew

private def wideToll (n M b : ℕ) (pos m : ℕ → ℕ) :=
  7^b * ∏ p ∈ indices 7, p^(m (pos p) * depth n 7 p + M * Nat.log p 6)

private theorem wide_size {n F M b : ℕ} {m pos : ℕ → ℕ}
    (hn : 14 ≤ n) (hm : ∑ s ∈ range 7, m s = M) (hF : 0 < F)
    (hv : ∀ p t : ℕ, p.Prime → 7 ≤ p → t < 7 → top n 7 p ∣ n-t →
      m t * depth n 7 p ≤ F.factorization p + (7^b : ℕ).factorization p)
    (ht : ∀ p, pos p < 7) (hd : ∀ p, top n 7 p ∣ n-pos p) :
    weightedBlock n m ≤ F * wideToll n M b pos m := by
  have ha : 0 < weightedBlock n m :=
    prod_pos (fun s hs => pow_pos (by have := mem_range.mp hs; omega) _)
  have hpr : 0 < ∏ p ∈ indices 7, p^(m (pos p) * depth n 7 p + M * Nat.log p 6) :=
    prod_pos (fun _ hp => pow_pos (mem_filter.mp hp).2.pos _)
  have hd' : 0 < wideToll n M b pos m := Nat.mul_pos (pow_pos (by decide) _) hpr
  apply Nat.le_of_dvd (by positivity)
  apply (Nat.factorization_prime_le_iff_dvd ha.ne' (by positivity)).mp
  intro p hp
  rw [Nat.factorization_mul hF.ne' hd'.ne', wideToll,
    Nat.factorization_mul (by positivity : (7:ℕ)^b ≠ 0) hpr.ne']
  simp only [add_apply, E699Whole.prime_product_factorization (indices 7)
    (fun _ h => (mem_filter.mp h).2)]
  have hu := weighted_cost hp (by omega) (ht p) (hd p) hm
  by_cases h : p ∈ indices 7
  · rw [ite_eq_left h]
    exact hu.trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  · have hpi : 7 ≤ p := by simpa [indices, hp] using h
    rw [ite_eq_right h, add_zero]
    rw [Nat.log_of_lt (by omega : 6 < p), Nat.mul_zero, Nat.add_zero] at hu
    exact hu.trans (hv p (pos p) hp hpi (ht p) (hd p))


private theorem wide_toll {n M b : ℕ} {m pos : ℕ → ℕ} :
    wideToll n M b pos m ≤ 2^(3*b+6*M) * ∏ p ∈ indices 7, top n 7 p ^ m (pos p) := by
  unfold wideToll top
  simp_rw [pow_add, Nat.mul_comm (m (pos _)) _, pow_mul]
  rw [prod_mul_distrib,
    Nat.mul_comm (∏ p ∈ indices 7, (p ^ depth n 7 p) ^ m (pos p)), ← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) b)
  calc
    _ = ∏ p ∈ indices 7, (p ^ Nat.log p 6)^M := by
      apply prod_congr rfl
      intro p _
      rw [← pow_mul, ← pow_mul, Nat.mul_comm M]
    _ ≤ _ := by
      rw [prod_pow]
      exact Nat.pow_le_pow_left (by decide +kernel) M

theorem weight_bound_wide_scaled {n F D M b B C T N d : ℕ} {m pos : ℕ → ℕ}
    (hn : 2^N ≤ n) (hn14 : 14 ≤ n) (hm : ∑ s ∈ range 7, m s = M)
    (hF : 0 < F) (hb : F ≤ 2^B * n^D)
    (hB : B+7*M+3*b ≤ C) (hC : C*d ≤ N*T)
    (hv : ∀ p t : ℕ, p.Prime → 7 ≤ p → t < 7 → top n 7 p ∣ n-t →
      m t * depth n 7 p ≤ F.factorization p + (7^b : ℕ).factorization p)
    (ht : ∀ p, pos p < 7) (hd : ∀ p, top n 7 p ∣ n-pos p) :
    M*d ≤ T + D*d + ∑ p ∈ indices 7, m (pos p) * Nat.clog n (top n 7 p ^ d) := by
  have hn1 : 1 < n := by omega
  let S := ∑ p ∈ indices 7, m (pos p)*Nat.clog n (top n 7 p ^ d)
  let U := ∏ p ∈ indices 7, top n 7 p ^ m (pos p)
  have h1 : n^M ≤ 2^M * weightedBlock n m := by
    rw [← hm, weightedBlock, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    apply prod_le_prod
    intro s hs
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by have := mem_range.mp hs; omega) _
  have hl : n^M ≤ 2^C * n^D * U := by
    calc
      _ ≤ 2^M * (F * wideToll n M b pos m) :=
        h1.trans (Nat.mul_le_mul_left _ (wide_size hn14 hm hF hv ht hd))
      _ ≤ 2^M * ((2^B * n^D) * (2^(3*b+6*M) * U)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hb wide_toll)
      _ = (2^M * 2^B * 2^(3*b+6*M)) * n^D * U := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by
        rw [← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)))
  have hu : U^d ≤ n^S := by
    unfold S U
    rw [← prod_pow, ← prod_pow_eq_pow_sum]
    apply prod_le_prod
    intro p _
    rw [← pow_mul, Nat.mul_comm (m (pos p)), pow_mul, Nat.mul_comm (m (pos p)), pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog hn1 _) _
  have hc : (2^C)^d ≤ n^T :=
    (show (2^C)^d ≤ (2^N)^T by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) hC).trans (Nat.pow_le_pow_left hn T)
  apply (Nat.pow_le_pow_iff_right hn1).mp
  rw [pow_mul, pow_add, pow_add, pow_mul]
  apply (Nat.pow_le_pow_left hl d).trans
  rw [mul_pow, mul_pow]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) hu


namespace Forest

theorem weightWide {n a b c d N T M D B r : ℕ} {m : ℕ → ℕ}
    (hn : 2^N ≤ n) (hn14 : 14 ≤ n) (hm : ∑ s ∈ range 7, m s = M)
    (hT : (B+7*M+3*r)*d ≤ N*T)
    (hpoly : ∃ F : ℕ, 0 < F ∧ F ≤ 2^B * n^D ∧
      ∀ p t : ℕ, p.Prime → 7 ≤ p → t < 7 → top n 7 p ∣ n-t →
        m t * depth n 7 p ≤ F.factorization p + (7^r : ℕ).factorization p)
    (hu : a < 7) (hv : b < 7) (hw : c < 7) (hs : AtSlots n a b c) :
    (M-D)*d ≤ T + m a*level d n 2 + m b*level d n 3 + m c*level d n 5 := by
  obtain ⟨pos,ht,hd,h2,h3,h5⟩ := route hu hv hw hs
  obtain ⟨F,hF,hB,hv'⟩ := hpoly
  have h := weight_bound_wide_scaled (m := m) hn hn14 hm hF hB (le_refl _) hT hv' ht hd
  rw [terms, h2, h3, h5] at h
  rw [Nat.sub_mul]
  omega

end Forest
end Erdos699.Seven
