module

public import Erdos699.SlotPeak

/-!
# Weighted products in the fourteenth column

We use the descending ramp and weighted comparison from Plasma's
Erdős 699 research notes. The comparison accepts any integer witness
which has the prescribed multiplicities on the residue triangle.
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen
open Slots Finset

def block (x : ℕ) (m : ℕ → ℕ) := ∏ s ∈ range 14, (x-s)^(m s)

theorem block_pos {x : ℕ} (hx : 14 ≤ x) (m : ℕ → ℕ) : 0 < block x m :=
  prod_pos (fun s hs => pow_pos (by have := mem_range.mp hs; omega) _)

theorem block_upper {x n D : ℕ} {m : ℕ → ℕ} (hx : x ≤ n)
    (hD : ∑ s ∈ range 14, m s = D) : block x m ≤ n^D := by
  rw [← hD, ← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => Nat.pow_le_pow_left (by omega) _)

theorem block_dvd {s x q : ℕ} (hs : s < 14) (h : s ≡ x [MOD q]) (m : ℕ → ℕ) :
    q^m s ∣ block x m :=
  (pow_dvd_pow_of_dvd h.dvd' _).trans
    (dvd_prod_of_mem (fun a => (x-a)^m a) (mem_range.mpr hs))

private theorem residue {q n t : ℕ} (ht : t ≤ n) (hq : t < q) (h : q ∣ n-t) :
    n % q = t := by
  have he := Nat.add_mod (n-t) t q
  rw [Nat.sub_add_cancel ht, Nat.mod_eq_zero_of_dvd h, zero_add, Nat.mod_mod,
    Nat.mod_eq_of_lt hq] at he
  exact he

private theorem other {n p s t : ℕ} (hp : p.Prime) (hn : 14 ≤ n)
    (ht : t < 14) (hd : top n 14 p ∣ n-t) (hs : s < 14) (hne : s ≠ t) :
    (n-s).factorization p ≤ Nat.log p 13 := by
  let d := (n-s).factorization p
  have hl : d ≤ depth n 14 p :=
    le_sup (f := fun u => (n-u).factorization p) (mem_range.mpr hs)
  apply Nat.le_log_of_pow_le hp.one_lt
  by_contra! hh
  change 13 < p^d at hh
  have a := residue (by omega : s ≤ n) (by omega : s < p^d) (Nat.ordProj_dvd _ _)
  have b := residue (by omega : t ≤ n) (by omega : t < p^d) ((pow_dvd_pow p hl).trans hd)
  exact hne (a.symm.trans b)

private theorem peak_cost {n p t M : ℕ} {m : ℕ → ℕ} (hp : p.Prime) (hn : 14 ≤ n)
    (ht : t < 14) (hd : top n 14 p ∣ n-t) (hm : ∑ s ∈ range 14, m s = M) :
    (block n m).factorization p ≤ m t * depth n 14 p + M * Nat.log p 13 := by
  unfold block
  rw [Nat.factorization_prod_apply (fun s hs =>
    pow_ne_zero _ (by have := mem_range.mp hs; omega : n-s ≠ 0))]
  simp only [Nat.factorization_pow, smul_apply, smul_eq_mul]
  calc
    _ ≤ ∑ s ∈ range 14, ((if s = t then m t * depth n 14 p else 0) +
        m s * Nat.log p 13) := by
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
  ∀ s t q : ℕ, s+t < 14 → s ≡ x [MOD q] → t ≡ y [MOD q] → q^m (s+t) ∣ F

theorem prime_bound {n j F : ℕ} {m : ℕ → ℕ} (hij : 14 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 14 ≤ q ∧ q ∣ Nat.gcd (n.choose 14) (n.choose j))
    (hF : 0 < F) (hv : Covers j (n-j) F m) (p t : ℕ) (hp : p.Prime) (hpi : 14 ≤ p)
    (ht : t < 14) (hd : top n 14 p ∣ n-t) :
    m t * depth n 14 p ≤ F.factorization p := by
  let k := depth n 14 p
  change m t * k ≤ _
  by_cases h0 : k = 0
  · simp [h0]
  have hkp : 0 < k := Nat.pos_of_ne_zero h0
  have h14 : 14 < p := lt_of_le_of_ne hpi (by rintro rfl; exact (by decide : ¬Nat.Prime 14) hp)
  have hq : 14 < p^k := h14.trans_le (Nat.le_self_pow hkp.ne' p)
  have hr := residue (by omega : t ≤ n) (by omega : t < p^k) hd
  have hp1 : p ∣ n.choose 14 := E699B3.dvd_choose_of_digit hp (by omega) hkp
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
  exact hv _ _ _ (hs'.trans_lt ht) (Nat.mod_mod _ _) (Nat.mod_mod _ _)

private def toll (n M : ℕ) (pos m : ℕ → ℕ) :=
  ∏ p ∈ indices 14, p^(m (pos p) * depth n 14 p + M * Nat.log p 13)

private theorem sizes {n F M : ℕ} {m pos : ℕ → ℕ}
    (hn : 14 ≤ n) (hm : ∑ s ∈ range 14, m s = M) (hF : 0 < F)
    (hv : ∀ p t : ℕ, p.Prime → 14 ≤ p → t < 14 → top n 14 p ∣ n-t →
      m t * depth n 14 p ≤ F.factorization p)
    (ht : ∀ p, pos p < 14) (hd : ∀ p, top n 14 p ∣ n-pos p) :
    block n m ≤ F * toll n M pos m := by
  have ha := block_pos hn m
  have hd' : 0 < toll n M pos m := prod_pos (fun _ hp => pow_pos (mem_filter.mp hp).2.pos _)
  apply Nat.le_of_dvd (by positivity)
  apply (Nat.factorization_prime_le_iff_dvd ha.ne' (by positivity)).mp
  intro p hp
  rw [Nat.factorization_mul hF.ne' hd'.ne']
  simp only [add_apply, toll, E699Whole.prime_product_factorization (indices 14)
    (fun _ h => (mem_filter.mp h).2)]
  have hu := peak_cost hp hn (ht p) (hd p) hm
  by_cases h : p ∈ indices 14
  · rw [ite_eq_left h]
    exact hu.trans (Nat.le_add_left _ _)
  · have hpi : 14 ≤ p := by simpa [indices, hp] using h
    rw [ite_eq_right h, add_zero]
    rw [Nat.log_of_lt (by omega : 13 < p), Nat.mul_zero, Nat.add_zero] at hu
    exact hu.trans (hv p (pos p) hp hpi (ht p) (hd p))

private theorem toll_eq (n M : ℕ) (m pos : ℕ → ℕ) :
    toll n M pos m = 360360^M * ∏ p ∈ indices 14, top n 14 p ^ m (pos p) := by
  unfold toll top
  simp_rw [pow_add, Nat.mul_comm (m (pos _)) _, Nat.mul_comm M, pow_mul]
  rw [prod_mul_distrib, prod_pow, Nat.mul_comm,
    show (∏ p ∈ indices 14, p^Nat.log p 13) = 360360 by decide +kernel]

theorem weighted {n j F M D E C : ℕ} {m pos : ℕ → ℕ}
    (hij : 14 < j) (hj : j ≤ n/2) (ht : ∀ p, pos p < 14)
    (hd : ∀ p, top n 14 p ∣ n-pos p)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 14 ≤ p ∧ p ∣ Nat.gcd (n.choose 14) (n.choose j))
    (hm : ∑ s ∈ range 14, m s = M) (hE : E+D = M)
    (hF : 0 < F) (hb : F ≤ C * n^D) (hv : Covers j (n-j) F m) :
    n^E ≤ 720720^M * C * ∏ p ∈ indices 14, top n 14 p ^ m (pos p) := by
  have h1 : n^M ≤ 2^M * block n m := by
    rw [← hm, block, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    apply prod_le_prod
    intro s hs
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by have := mem_range.mp hs; omega) _
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < n) D)
  calc
    _ = n^M := by rw [← pow_add, hE]
    _ ≤ 2^M * (F * toll n M pos m) :=
      h1.trans (Nat.mul_le_mul_left _ (sizes (by omega) hm hF
        (prime_bound hij hj hbad hF hv) ht hd))
    _ ≤ 2^M * (C * n^D * toll n M pos m) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
    _ = _ := by
      rw [toll_eq, show (720720 : ℕ) = 2*360360 by decide, mul_pow]
      exact (show ∀ a b c d e : ℕ, a * (b*c*(d*e)) = a*d*b*e*c by intros; ring) _ _ _ _ _

theorem ramp_general {n j K M A E : ℕ} (hij : 14 < j) (hj : j ≤ n/2)
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 14) (hd : ∀ p, top n 14 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 14 ≤ q ∧ q ∣ Nat.gcd (n.choose 14) (n.choose j))
    (hm : ∑ s ∈ range 14, (2*K-s) = M) (ha : ∑ s ∈ range 14, (K-s) = A)
    (he : E+(A+A) = M) :
    n^E ≤ 720720^M * ∏ p ∈ indices 14, top n 14 p ^ (2*K-pos p) := by
  let w := fun s : ℕ => K-s
  let F := block j w * block (n-j) w
  have hF : 0 < F := Nat.mul_pos (block_pos (by omega) _) (block_pos (by omega) _)
  have hb : F ≤ 1 * n^(A+A) := by
    rw [one_mul, pow_add]
    exact Nat.mul_le_mul (block_upper (by omega : j ≤ n) ha)
      (block_upper (Nat.sub_le n j) ha)
  have hv : Covers j (n-j) F (fun s => 2*K-s) := by
    intro s t q hst hs ht'
    apply (pow_dvd_pow q (by omega : 2*K-(s+t) ≤ (K-s)+(K-t))).trans
    rw [pow_add]
    exact mul_dvd_mul (block_dvd (by omega) hs w) (block_dvd (by omega) ht' w)
  simpa only [mul_one] using weighted hij hj ht hd hbad hm he hF hb hv

theorem ramp {n j : ℕ} (hij : 14 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 14) (hd : ∀ p, top n 14 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 14 ≤ q ∧ q ∣ Nat.gcd (n.choose 14) (n.choose j)) :
    n^71 ≤ 2^3200 * ∏ p ∈ indices 14, top n 14 p ^ (18-pos p) := by
  exact (ramp_general (K:=9) (M:=161) (A:=45) (E:=71) hij hj ht hd hbad
    (by decide +kernel) (by decide +kernel) (by decide)).trans
    (Nat.mul_le_mul_right _ (by decide +kernel))

end Erdos699.Peaks.Fourteen
