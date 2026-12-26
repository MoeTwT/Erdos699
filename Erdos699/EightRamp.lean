module

public import Erdos699.NineJointCapacity

/-!
# Weighted products in the eighth column with one low residue

We adapt the weighted comparison from Plasma's
Erdős 699 research notes. The comparison accepts any integer witness
which has the prescribed multiplicities on the residue triangle.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Finset

def block (x : ℕ) (m : ℕ → ℕ) := ∏ s ∈ range 8, (x-s)^(m s)

theorem block_pos {x : ℕ} (hx : 8 ≤ x) (m : ℕ → ℕ) : 0 < block x m :=
  prod_pos (fun s hs => pow_pos (by have := mem_range.mp hs; omega) _)

theorem block_upper {x n D : ℕ} {m : ℕ → ℕ} (hx : x ≤ n)
    (hD : ∑ s ∈ range 8, m s = D) : block x m ≤ n^D := by
  rw [← hD, ← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => Nat.pow_le_pow_left (by omega) _)

theorem block_dvd {s x q : ℕ} (hs : s < 8) (h : s ≡ x [MOD q]) (m : ℕ → ℕ) :
    q^m s ∣ block x m :=
  (pow_dvd_pow_of_dvd h.dvd' _).trans
    (dvd_prod_of_mem (fun a => (x-a)^m a) (mem_range.mpr hs))

private theorem residue {q n t : ℕ} (ht : t ≤ n) (hq : t < q) (h : q ∣ n-t) :
    n % q = t := by
  have he := Nat.add_mod (n-t) t q
  rw [Nat.sub_add_cancel ht, Nat.mod_eq_zero_of_dvd h, zero_add, Nat.mod_mod,
    Nat.mod_eq_of_lt hq] at he
  exact he

private theorem other {n p s t : ℕ} (hp : p.Prime) (hn : 8 ≤ n)
    (ht : t < 8) (hd : top n 8 p ∣ n-t) (hs : s < 8) (hne : s ≠ t) :
    (n-s).factorization p ≤ Nat.log p 7 := by
  let d := (n-s).factorization p
  have hl : d ≤ depth n 8 p :=
    le_sup (f := fun u => (n-u).factorization p) (mem_range.mpr hs)
  apply Nat.le_log_of_pow_le hp.one_lt
  by_contra! hh
  change 7 < p^d at hh
  have a := residue (by omega : s ≤ n) (by omega : s < p^d) (Nat.ordProj_dvd _ _)
  have b := residue (by omega : t ≤ n) (by omega : t < p^d) ((pow_dvd_pow p hl).trans hd)
  exact hne (a.symm.trans b)

private theorem peak_cost {n p t M : ℕ} {m : ℕ → ℕ} (hp : p.Prime) (hn : 8 ≤ n)
    (ht : t < 8) (hd : top n 8 p ∣ n-t) (hm : ∑ s ∈ range 8, m s = M) :
    (block n m).factorization p ≤ m t * depth n 8 p + M * Nat.log p 7 := by
  unfold block
  rw [Nat.factorization_prod_apply (fun s hs =>
    pow_ne_zero _ (by have := mem_range.mp hs; omega : n-s ≠ 0))]
  simp only [Nat.factorization_pow, smul_apply, smul_eq_mul]
  calc
    _ ≤ ∑ s ∈ range 8, ((if s = t then m t * depth n 8 p else 0) +
        m s * Nat.log p 7) := by
      apply sum_le_sum
      intro s hs
      by_cases h : s = t
      · subst s
        rw [ite_eq_left rfl]
        exact (Nat.mul_le_mul_left _ (le_sup (f := fun u => (n-u).factorization p) hs)).trans
          (Nat.le_add_right _ _)
      · rw [ite_eq_right h, zero_add]
        exact Nat.mul_le_mul_left _ (other hp hn ht hd (mem_range.mp hs) h)
    _ = _ := by rw [sum_add_distrib, ← sum_mul, hm]; simp [ht]

/-- A witness only has to be checked on the residue triangle. -/
def Covers (x y F : ℕ) (m : ℕ → ℕ) : Prop :=
  ∀ s t q : ℕ, s+t < 8 → s ≡ x [MOD q] → t ≡ y [MOD q] → q^m (s+t) ∣ F


/-- We can omit one prime when the column has a low residue at its full peak. -/
private theorem aligned {n j F p t : ℕ} {m : ℕ → ℕ}
    (hj : j ≤ n) (hF : 0 < F) (hv : Covers j (n-j) F m)
    (hp : p.Prime) (ht : t < 8) (htn : t ≤ n) (hd : top n 8 p ∣ n-t)
    (hs : j % top n 8 p ≤ t) :
    m t * depth n 8 p ≤ F.factorization p := by
  let q := top n 8 p
  let s := j % q
  have hst : s + (t-s) = t := Nat.add_sub_of_le hs
  have hx : s ≡ j [MOD q] := Nat.mod_modEq j q
  have hy : t - s ≡ n-j [MOD q] := by
    apply Nat.ModEq.add_left_cancel hx
    rw [hst, Nat.add_sub_of_le hj]
    exact (Nat.modEq_iff_dvd' htn).mpr hd
  apply (hp.pow_dvd_iff_le_factorization hF.ne').mp
  rw [Nat.mul_comm, pow_mul]
  simpa only [hst, q, top] using hv s (t-s) q (hst.trans_lt ht) hx hy

theorem prime_bound {n j F : ℕ} {m : ℕ → ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hF : 0 < F) (hv : Covers j (n-j) F m) (p t : ℕ) (hp : p.Prime) (hpi : 8 ≤ p)
    (ht : t < 8) (hd : top n 8 p ∣ n-t) :
    m t * depth n 8 p ≤ F.factorization p := by
  let k := depth n 8 p
  change m t * k ≤ _
  by_cases h0 : k = 0
  · simp [h0]
  have hkp : 0 < k := Nat.pos_of_ne_zero h0
  have h9 : 8 < p := lt_of_le_of_ne hpi (by rintro rfl; exact (by decide : ¬Nat.Prime 8) hp)
  have hq : 8 < p^k := h9.trans_le (Nat.le_self_pow hkp.ne' p)
  have hr := residue (by omega : t ≤ n) (by omega : t < p^k) hd
  have hp1 : p ∣ n.choose 8 := E699B3.dvd_choose_of_digit hp (by omega) hkp
    (by rw [hr, Nat.mod_eq_of_lt hq]; exact ht)
  have hs : j % p^k ≤ t := by
    by_contra! h
    have hp2 := E699B3.dvd_choose_of_digit hp (by omega : j ≤ n) hkp (by omega)
    exact hbad ⟨p,hp,hpi,Nat.dvd_gcd hp1 hp2⟩

  exact aligned (by omega) hF hv hp ht (by omega) hd hs

private def toll (b n M : ℕ) (pos m : ℕ → ℕ) :=
  ∏ p ∈ indices 8, p^((if p = b then 0 else m (pos p) * depth n 8 p) + M * Nat.log p 7)

private theorem sizes {b n F M : ℕ} {m pos : ℕ → ℕ}
    (hn : 8 ≤ n) (hm : ∑ s ∈ range 8, m s = M) (hF : 0 < F)
    (hb : m (pos b) * depth n 8 b ≤ F.factorization b)
    (hv : ∀ p t : ℕ, p.Prime → 8 ≤ p → t < 8 → top n 8 p ∣ n-t →
      m t * depth n 8 p ≤ F.factorization p)
    (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p) :
    block n m ≤ F * toll b n M pos m := by
  have ha := block_pos hn m
  have hd' : 0 < toll b n M pos m := prod_pos (fun _ hp => pow_pos (mem_filter.mp hp).2.pos _)
  apply Nat.le_of_dvd (by positivity)
  apply (Nat.factorization_prime_le_iff_dvd ha.ne' (by positivity)).mp
  intro p hp
  rw [Nat.factorization_mul hF.ne' hd'.ne']
  simp only [add_apply, toll, E699Whole.prime_product_factorization (indices 8)
    (fun _ h => (mem_filter.mp h).2)]
  have hu := peak_cost hp hn (ht p) (hd p) hm
  by_cases h : p ∈ indices 8
  · rw [ite_eq_left h]
    by_cases he : p = b
    · subst p
      rw [ite_eq_left rfl, zero_add]
      exact hu.trans (Nat.add_le_add_right hb _)
    · rw [ite_eq_right he]
      exact hu.trans (Nat.le_add_left _ _)
  · have hpi : 8 ≤ p := by simpa [indices, hp] using h
    rw [ite_eq_right h, add_zero]
    rw [Nat.log_of_lt (by omega : 7 < p), Nat.mul_zero, Nat.add_zero] at hu
    exact hu.trans (hv p (pos p) hp hpi (ht p) (hd p))

private theorem toll_eq (b n M : ℕ) (m pos : ℕ → ℕ) :
    toll b n M pos m = 420^M * ∏ p ∈ (indices 8).filter (· ≠ b), top n 8 p ^ m (pos p) := by
  unfold toll
  simp_rw [pow_add]
  rw [prod_mul_distrib, prod_filter, Nat.mul_comm (420^M)]
  congr 1
  · apply prod_congr rfl
    intro p _
    by_cases e : p = b
    · simp [e]
    · rw [ite_eq_right e, ite_eq_left (show p ≠ b from e), top]
      rw [← pow_mul, Nat.mul_comm]
  · simp_rw [Nat.mul_comm M, pow_mul]
    rw [prod_pow, show (∏ p ∈ indices 8, p^Nat.log p 7) = 420 by decide +kernel]

theorem weighted {b n j F M D E C : ℕ} {m pos : ℕ → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2) (ht : ∀ p, pos p < 8)
    (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hal : m (pos b) * depth n 8 b ≤ F.factorization b)
    (hm : ∑ s ∈ range 8, m s = M) (hE : E+D = M)
    (hF : 0 < F) (hb : F ≤ C * n^D) (hv : Covers j (n-j) F m) :
    n^E ≤ 840^M * C * ∏ p ∈ (indices 8).filter (· ≠ b), top n 8 p ^ m (pos p) := by
  have h1 : n^M ≤ 2^M * block n m := by
    rw [← hm, block, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    apply prod_le_prod
    intro s hs
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by have := mem_range.mp hs; omega) _
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < n) D)
  calc
    _ = n^M := by rw [← pow_add, hE]
    _ ≤ 2^M * (F * toll b n M pos m) :=
      h1.trans (Nat.mul_le_mul_left _ (sizes (by omega) hm hF hal
        (prime_bound hij hj hbad hF hv) ht hd))
    _ ≤ 2^M * (C * n^D * toll b n M pos m) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
    _ = _ := by
      rw [toll_eq, show (840 : ℕ) = 2*420 by decide, mul_pow]
      exact (show ∀ a b c d e : ℕ, a * (b*c*(d*e)) = a*d*b*e*c by intros; ring) _ _ _ _ _

end Erdos699.Peaks.Eight
