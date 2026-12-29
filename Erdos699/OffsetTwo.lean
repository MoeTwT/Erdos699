module

public import Erdos699.RowSlope

/-!
# Two adjacent labels at offset one when a large power divides n minus two

For a failure, write n = c P + 2 and j = a P + s with 0 < a < c and
s ≤ 2. The two absolute values from the support lemma at offset one
are bounded by 2c and c in some order. Neither is zero. Their product cannot absorb
c P + 1 once P reaches 2 B c, where B pays for small prime powers.
-/

@[expose] public section
namespace Erdos699.Row.Shift

private theorem two_labels {c a P n j s : ℕ} (hn : n = c*P + 2)
    (hj : j = a*P + s) (hj1 : 1 ≤ j) (hs : s ≤ 2) (ha : 0 < a) (hac : a < c) :
    let x := Nat.dist (c*j) (a*(n-1))
    let y := Nat.dist (c*(j-1)) (a*(n-1))
    0 < x ∧ 0 < y ∧ (x ≤ 2*c ∧ y ≤ c ∨ x ≤ c ∧ y ≤ 2*c) := by
  have h : c*j + a = a*(n-1) + c*s := by
    rw [hj, show n-1 = c*P+1 by omega]
    ring
  have h' : c*(j-1) + c = c*j := by
    rw [← Nat.mul_succ, show (j-1).succ = j by omega]
  have aux (x y z : ℕ) (hx : x+a = z+c*s) (hy : y+c = x) :
      0 < Nat.dist x z ∧ 0 < Nat.dist y z ∧
        (Nat.dist x z ≤ 2*c ∧ Nat.dist y z ≤ c ∨ Nat.dist x z ≤ c ∧ Nat.dist y z ≤ 2*c) := by
    simp only [Nat.dist_eq_max_sub_min, max_def, min_def]
    interval_cases s <;> split_ifs <;> omega
  exact aux _ _ _ h h'

/-- The general comparison needs only a bound for the small prime powers
in n−1. The multiplier c and the budget B may both grow. -/
theorem offset_two_of_allowed {n i j c p e B : ℕ}
    (hi : 3 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hp : p.Prime) (hip : i ≤ p) (hP : i < p^e) (hn : n = c*p^e + 2)
    (hB : 0 < B) (hs : allowed (n-1) i B) (hlarge : 2*B*c ≤ p^e) :
    ∃ q : ℕ, q.Prime ∧ i ≤ q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  have he : 0 < e := by
    by_contra! h
    rw [show e = 0 by omega, pow_zero] at hP
    omega
  have hr : n % p^e = 2 := by
    rw [hn, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hrj : j % p^e ≤ 2 := by
    by_contra! h
    apply hbad ⟨p,hp,hip,Nat.dvd_gcd ?_ ?_⟩
    · apply E699B3.dvd_choose_of_digit hp (by omega) he
      rw [hr,Nat.mod_eq_of_lt hP]
      omega
    · apply E699B3.dvd_choose_of_digit hp (by omega) he
      rwa [hr]
  let a := j / p^e
  have hja : j = a*p^e + j % p^e := (Nat.div_add_mod' j (p^e)).symm
  have ha : 0 < a := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, zero_mul, zero_add] at hja
    exact (show 2 < j by omega).not_ge (hja.trans_le hrj)
  have hac : a < c := by
    have hle : a*p^e ≤ j := Nat.div_mul_le_self j (p^e)
    exact Nat.lt_of_mul_lt_mul_right (hle.trans_lt (by omega : j < c*p^e))
  obtain ⟨hx,hy,hxy⟩ := two_labels hn hja (by omega) hrj ha hac
  have hd := support (q:=c) (a:=a) hij hj hbad (by omega : 1 < i) hs hB
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.sub_zero] at hd
  have hu : n-1 ≤ B*(2*c*c) := by
    apply (Nat.le_of_dvd (Nat.mul_pos hB (Nat.mul_pos hx hy)) hd).trans
    apply Nat.mul_le_mul_left
    rcases hxy with ⟨hx',hy'⟩ | ⟨hx',hy'⟩
    · exact Nat.mul_le_mul hx' hy'
    · exact (Nat.mul_le_mul hx' hy').trans_eq (Nat.mul_comm _ _)
  have hl := Nat.mul_le_mul_left c hlarge
  rw [show c * (2*B*c) = B * (2*c*c) by ring] at hl
  omega

private theorem first_allowed {n i M : ℕ} (hc : Nat.Coprime (n-1) M)
    (hm : ∀ p : ℕ, p.Prime → p ≤ i → p ∣ M) : allowed (n-1) i 1 := by
  intro p k hp hd hs
  by_cases hk : k = 0
  · simp [hk]
  have hpk := Nat.le_self_pow hk p
  have hg := Nat.dvd_gcd ((dvd_pow_self p hk).trans hd) (hm p hp (by omega))
  rw [hc.gcd_eq_one] at hg
  exact (hp.ne_one (Nat.eq_one_of_dvd_one hg)).elim

private theorem first_eight {n i : ℕ} (hi : i ≤ 8) (hc : Nat.Coprime (n-1) 210) :
    allowed (n-1) i 1 := by
  have hm : ∀ p : Fin 9, p.val.Prime → p.val ∣ 210 := by decide +kernel
  exact first_allowed hc fun p hp hpi => hm ⟨p,by omega⟩ hp

private theorem small_window {n i j c p e : ℕ}
    (hi : 3 ≤ i) (hi8 : i ≤ 8) (hij : i < j) (hj : j ≤ n/2)
    (hp : p.Prime) (hip : i ≤ p) (hn : n = c*p^e + 2)
    (hs : allowed (n-1) i 1) (hlarge : 2*c ≤ p^e) :
    ∃ q : ℕ, q.Prime ∧ i ≤ q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_cases hP : i < p^e
  · exact offset_two_of_allowed hi hij hj hp hip hP hn (by decide) hs
      (by simpa only [Nat.mul_one] using hlarge)
  have hsmall := Nat.mul_le_mul (show c ≤ 4 by omega) (show p^e ≤ 8 by omega)
  exact E699H1.twelve_mul n i j (by omega) hij hj (by omega)

private theorem small_square {n i j p e : ℕ}
    (hi : 3 ≤ i) (hi8 : i ≤ 8) (hij : i < j) (hj : j ≤ n/2)
    (hp : p.Prime) (hip : i ≤ p) (hd : p^e ∣ n-2)
    (hs : allowed (n-1) i 1) (hlarge : 2*(n-2) ≤ (p^e)^2) :
    ∃ q : ℕ, q.Prime ∧ i ≤ q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j) := by
  obtain ⟨c,hc'⟩ := hd
  have hn : n = c*p^e + 2 := by rw [Nat.mul_comm c]; omega
  apply small_window hi hi8 hij hj hp hip hn hs
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos e)
  rw [Nat.mul_assoc, Nat.mul_comm c, ← hc', ← pow_two]
  exact hlarge

/-- The same row criterion handles all columns from three to eight. -/
theorem offset_two {n i j c p e : ℕ}
    (hi : 3 ≤ i) (hi8 : i ≤ 8) (hij : i < j) (hj : j ≤ n/2)
    (hp : p.Prime) (hip : i ≤ p) (hn : n = c*p^e + 2)
    (hc : Nat.Coprime (n-1) 210) (hlarge : 2*c ≤ p^e) :
    ∃ q : ℕ, q.Prime ∧ i ≤ q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j) :=
  small_window hi hi8 hij hj hp hip hn (first_eight hi8 hc) hlarge

/-- Equivalently, test only the size of a prime power dividing n−2. -/
theorem offset_two_square {n i j p e : ℕ}
    (hi : 3 ≤ i) (hi8 : i ≤ 8) (hij : i < j) (hj : j ≤ n/2)
    (hp : p.Prime) (hip : i ≤ p) (hd : p^e ∣ n-2)
    (hc : Nat.Coprime (n-1) 210) (hlarge : 2*(n-2) ≤ (p^e)^2) :
    ∃ q : ℕ, q.Prime ∧ i ≤ q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j) :=
  small_square hi hi8 hij hj hp hip hd (first_eight hi8 hc) hlarge

/-- Through column six, the first offset may contain arbitrary powers of seven. -/
theorem offset_two_square_six {n i j p e : ℕ}
    (hi : 3 ≤ i) (hi6 : i ≤ 6) (hij : i < j) (hj : j ≤ n/2)
    (hp : p.Prime) (hip : i ≤ p) (hd : p^e ∣ n-2)
    (hc : Nat.Coprime (n-1) 30) (hlarge : 2*(n-2) ≤ (p^e)^2) :
    ∃ q : ℕ, q.Prime ∧ i ≤ q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j) := by
  have hm : ∀ p : Fin 7, p.val.Prime → p.val ∣ 30 := by decide +kernel
  exact small_square hi (by omega) hij hj hp hip hd
    (first_allowed hc fun p hp hpi => hm ⟨p,by omega⟩ hp) hlarge

end Erdos699.Row.Shift
