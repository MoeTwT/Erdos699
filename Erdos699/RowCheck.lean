module

public import Erdos699.RowSlope

/-!
# Checking the divisors of fixed slope constants

Each positive divisor is tested either directly or as the complementary
factor of a divisor at most the square root. For compatible rows, two
carry digits certify the same prime in both binomial coefficients.
-/

@[expose] public section
namespace Erdos699.Row

def divisors (C t : ℕ) (test : ℕ → Bool) : Bool :=
  decide (0 < C) && (List.range' 1 C.sqrt).all fun d =>
    if d ∣ C then test (d+t) && test (C/d+t) else true

theorem divisors_sound {n t C : ℕ} {test : ℕ → Bool} (ht : t < n)
    (hd : n-t ∣ C) (h : divisors C t test = true) : test n = true := by
  simp only [divisors, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range'_1] at h
  obtain ⟨x,hx⟩ := hd
  have hu : 0 < x := Nat.pos_of_mul_pos_left (hx ▸ h.1 : 0 < (n-t)*x)
  have hw {d : ℕ} (hpos : 0 < d) (hsmall : d*d ≤ C) (hdv : d ∣ C) :
      test (d+t) = true ∧ test (C/d+t) = true := by
    have h0 := h.2 d ⟨hpos,by have := Nat.le_sqrt.mpr hsmall; omega⟩
    simpa only [ite_eq_left hdv,Bool.and_eq_true] using h0
  rcases le_total (n-t) x with h1 | h1
  · have h2 := hw (by omega : 0 < n-t) ((Nat.mul_le_mul_left _ h1).trans_eq hx.symm) ⟨x,hx⟩
    rw [Nat.sub_add_cancel ht.le] at h2
    exact h2.1
  · have h2 := hw hu ((Nat.mul_le_mul_right _ h1).trans_eq hx.symm)
      ⟨n-t, hx.trans (Nat.mul_comm _ _)⟩
    have h3 := h2.2
    rw [hx, Nat.mul_div_cancel _ hu, Nat.sub_add_cancel ht.le] at h3
    exact h3

abbrev Digit := ℕ × ℕ × ℕ

def witness (n i j : ℕ) (w : Digit) : Bool :=
  let (p,d,k) := w
  decide (p.Prime ∧ i ≤ p ∧ 0 < d ∧ 0 < k ∧
    n % p^d < i % p^d ∧ n % p^k < j % p^k)

def rowOK (i e f s a q : ℕ) (L : List Digit) (n : ℕ) : Bool :=
  let j := a*n/q
  if n%6 = s ∧ ¬2^(e+1) ∣ n ∧ ¬3^(f+1) ∣ n ∧ q*j = a*n ∧ 12*i < j ∧ j ≤ n/2
  then L.any (witness n i j)
  else true

def shift (s : ℕ) := if s = 0 ∨ s = 2 then 1 else if s = 1 ∨ s = 3 then 2 else s-1

def check (i e f : ℕ) (L : List Digit) : Bool :=
  (List.range 6).all fun s =>
    let q := scale i e f s
    let t := shift s
    (List.range' 1 (q/2)).all fun a =>
      decide (t < i ∧ t ≤ 4 ∧ ¬ 2 ∣ (s+6-t) ∧ ¬3 ∣ (s+6-t)) &&
      divisors (constant i a q t) t (rowOK i e f s a q L)

theorem sound {n i j e f : ℕ} {L : List Digit} (hi : i = 4 ∨ i = 5)
    (hij : i < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hc : check i e f L = true) : 2^(e+1) ∣ n ∨ 3^(f+1) ∣ n := by
  by_contra! h
  obtain ⟨he,hf⟩ := h
  have hj' : 12*i < j := lt_of_not_ge (fun h' =>
    hbad (E699H1.twelve_mul n i j (by omega) hij hj h'))
  obtain ⟨a,ha,ha',heq⟩ := slope hi hij hj hbad he hf
  let s := n%6
  let q := scale i e f s
  let t := shift s
  have hq : 0 < q := scale_pos _ _ _ _
  simp only [check, List.all_eq_true, List.mem_range, List.mem_range'_1, Bool.and_eq_true,
    decide_eq_true_eq] at hc
  have hx := hc s (Nat.mod_lt _ (by decide)) a ⟨ha,by unfold s; omega⟩
  have ht : t < i ∧ t ≤ 4 ∧ ¬2 ∣ s+6-t ∧ ¬3 ∣ s+6-t := hx.1
  have hw : ¬2 ∣ n-t ∧ ¬3 ∣ n-t := by unfold s at ht; omega
  have hd := fixed hi hij hj hbad ht.1 hw heq
  have hr := divisors_sound (by omega : t < n) hd hx.2
  have hdiv : a*n / scale i e f s = j := by
    rw [← heq]
    exact Nat.mul_div_cancel_left _ hq
  have ht' : n%6 = s ∧ ¬2^(e+1) ∣ n ∧ ¬3^(f+1) ∣ n ∧
      scale i e f s*j = a*n ∧ 12*i < j ∧ j ≤ n/2 := ⟨rfl,he,hf,heq,hj',hj⟩
  simp only [rowOK,hdiv,ite_eq_left ht',List.any_eq_true] at hr
  obtain ⟨⟨p,d,k⟩,_,hw⟩ := hr
  simp only [witness, decide_eq_true_eq] at hw
  obtain ⟨hp,hpi,hd',hk,hi',hj''⟩ := hw
  exact hbad ⟨p,hp,hpi,Nat.dvd_gcd
    (E699B3.dvd_choose_of_digit hp (by omega) hd' hi')
    (E699B3.dvd_choose_of_digit hp (by omega) hk hj'')⟩

end Erdos699.Row
