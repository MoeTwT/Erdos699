module

public import Erdos699.SevenLimits
public import Erdos699.SevenDeterminant

/-!
# Comparing peak powers in different exceptional rows

For rows n < m the smaller power of each prime divides both labelled
factors. The products for two or three primes will divide a small
linear combination of the rows. These estimates also cover mixed
products where the smaller powers come from different rows.
-/

@[expose] public section
namespace Erdos699.Seven
open Peaks Peaks.Slots

set_option exponentiation.threshold 1000000

private theorem from_level {n p k : ℕ} (h : k < Ten.level n 7 p) :
    n^k < (top n 7 p)^2400 := by
  by_contra! hu
  exact (not_le_of_gt h) (Nat.clog_le_of_le_pow hu)

/-- All three leading prime powers are strictly larger than the square root of the row. -/
theorem large_powers {n : ℕ} (h : Bad n) :
    n < (top n 7 2)^2 ∧ n < (top n 7 3)^2 ∧ n < (top n 7 5)^2 := by
  obtain ⟨ha,hb,hc,_⟩ := limits h
  have step (p : ℕ) (hp : 1200 < Ten.level n 7 p) : n < (top n 7 p)^2 := by
    have hu := from_level hp
    rw [show 2400 = 2*1200 by decide, pow_mul] at hu
    exact (Nat.pow_lt_pow_iff_left (by decide : 1200 ≠ 0)).mp hu
  exact ⟨step 2 (by omega), step 3 (by omega), step 5 (by omega)⟩

/-- Each of the three consecutive factors has one such prime power. -/
theorem dominant {n : ℕ} (h : Bad n) (t : ℕ) (ht : t < 3) :
    ∃ p ∈ ({2,3,5} : Finset ℕ), ∃ e : ℕ, p^e ∣ n-t ∧ n < (p^e)^2 := by
  obtain ⟨h₂,h₃,h₅⟩ := large_powers h
  obtain ⟨j,hij,hj,hbad⟩ := h
  obtain ⟨hp,d₂,d₃,d₅⟩ := pattern hij hj hbad
  have hx : t ∈ ({n%8,n%9,n%25} : Finset ℕ) := by
    rw [tag_shape hp]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨2, by decide, depth n 7 2, d₂, h₂⟩
  · exact ⟨3, by decide, depth n 7 3, d₃, h₃⟩
  · exact ⟨5, by decide, depth n 7 5, d₅, h₅⟩

private theorem combine {n a b x y k : ℕ} (hn : 0 < n) (hk : k ≤ a+b)
    (ha : n^a < x^2400) (hb : n^b < y^2400) : n^k < (x*y)^2400 := by
  apply (Nat.pow_le_pow_right hn hk).trans_lt
  rw [pow_add, mul_pow]
  exact Nat.mul_lt_mul_of_lt_of_lt ha hb

private structure PowerBounds (n x y z : ℕ) : Prop where
  two : n^1533 < x^2400
  three : n^1205 < y^2400
  five : n^1205 < z^2400
  xy : n^2699 < (x*y)^2400
  xz : n^2933 < (x*z)^2400
  yz : n^2699 < (y*z)^2400
  xyz : n^5098 < (x*y*z)^2400

private theorem powers {n : ℕ} (h : Bad n) :
    PowerBounds n (top n 7 2) (top n 7 3) (top n 7 5) := by
  have hn := floor_of_bad h
  have h0 : 0 < n := by omega
  obtain ⟨ha,hb,hc,hs,ht,_⟩ := limits h
  have ua := Ten.level_max (by decide : 1 ≤ 7) (show 7 ≤ n by omega) 2
  have uc := Ten.level_max (by decide : 1 ≤ 7) (show 7 ≤ n by omega) 5
  have hx := from_level (show Ten.level n 7 2 - 1 < Ten.level n 7 2 by omega)
  have hy := from_level (show Ten.level n 7 3 - 1 < Ten.level n 7 3 by omega)
  have hz := from_level (show Ten.level n 7 5 - 1 < Ten.level n 7 5 by omega)
  refine ⟨from_level ha,from_level (by omega),from_level (by omega),combine h0 (by omega) hx hy,
    combine h0 (by omega) hx hz,combine h0 (by omega) hy hz,?_⟩
  · exact combine h0 (by omega) (combine h0 le_rfl hx hy) hz

/-- Exchange the larger exponent onto the smaller base. -/
private theorem exchange {n m a b : ℕ} (hnm : n ≤ m) (h : b ≤ a) :
    n^a * m^b ≤ n^b * m^a := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_add, mul_right_comm, ← mul_assoc (n^b) (m^b) (m^t)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnm _)

private theorem mixed_three {n m a b c x y z : ℕ} (hn : 0 < n) (hnm : n < m)
    (h : PowerBounds n a b c) (k : PowerBounds m x y z) :
    n^5098 < (min a x * min b y * min c z)^2400 ∨
      n^2699 * m^1205 < (min a x * min b y * min c z)^2400 := by
  have hm := hn.trans hnm
  have sm {u v : ℕ} (hu : n^2699 < u^2400) (hv : m^1205 < v^2400) :
      n^2699 * m^1205 < (u*v)^2400 := by
    rw [mul_pow]
    exact Nat.mul_lt_mul_of_lt_of_lt hu hv
  have lg {u v : ℕ} (hu : m^2699 < u^2400) (hv : n^1205 < v^2400) :
      n^2699 * m^1205 < (u*v)^2400 := by
    rw [mul_pow, mul_comm (u^2400)]
    exact (exchange hnm.le (by decide : 1205 ≤ 2699)).trans_lt
      (Nat.mul_lt_mul_of_lt_of_lt hv hu)
  rcases min_choice a x with e | e <;> rcases min_choice b y with f | f <;>
    rcases min_choice c z with g | g <;> rw [e,f,g]
  · exact .inl h.xyz
  · exact .inr (sm h.xy k.five)
  · rw [mul_right_comm]
    exact .inr (sm ((Nat.pow_le_pow_right hn (by decide : 2699 ≤ 2933)).trans_lt h.xz) k.three)
  · rw [mul_assoc, mul_comm]
    exact .inr (lg k.yz ((Nat.pow_le_pow_right hn (by decide : 1205 ≤ 1533)).trans_lt h.two))
  · rw [mul_assoc, mul_comm]
    exact .inr (sm h.yz ((Nat.pow_le_pow_right hm (by decide : 1205 ≤ 1533)).trans_lt k.two))
  · rw [mul_right_comm]
    exact .inr (lg ((Nat.pow_le_pow_right hm (by decide : 2699 ≤ 2933)).trans_lt k.xz) h.three)
  · exact .inr (lg k.xy h.five)
  · exact .inl ((Nat.pow_le_pow_left hnm.le _).trans_lt k.xyz)

/-- A small gap would make the product of the common prime powers too small. -/
private theorem far {n m d u v p q : ℕ} (hn : 2^524288 ≤ n) (hnm : n < m)
    (hd : d ≤ 4*m) (h : n^u*m^v < d^2400)
    (hq : 0 < q) (hp : q ≤ p) (hu : 1 ≤ u) (hv : v ≤ 2400)
    (hcost : p*(2400-v) ≤ q*(u-1)) : n^p < (m-n)^q := by
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by omega
  let z := max n (m-n)
  have hm : m ≤ 2*z := by unfold z; omega
  have hl : n^u < 4^2400 * m^(2400-v) := by
    apply Nat.lt_of_mul_lt_mul_right (a := m^v)
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hv, ← mul_pow]
    exact h.trans_le (Nat.pow_le_pow_left hd _)
  have hl' : n^(u-1) < z^(2400-v) := by
    have hconst : 4^2400 * 2^(2400-v) ≤ n := by
      rw [show 4 = 2^2 by decide, ← pow_mul, ← pow_add]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2*2400+(2400-v) ≤ 524288)).trans hn
    have hh := hl.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _))
    rw [mul_pow, ← mul_assoc] at hh
    have h' := hh.trans_le (Nat.mul_le_mul_right (z^(2400-v)) hconst)
    nth_rw 1 [show u = 1+(u-1) by omega] at h'
    rw [pow_add, pow_one] at h'
    exact Nat.lt_of_mul_lt_mul_left h'
  by_contra! hle
  have hz : z^q ≤ n^p := by
    unfold z
    rcases le_total n (m-n) with e|e
    · rw [max_eq_right e]
      exact hle
    · rw [max_eq_left e]
      exact Nat.pow_le_pow_right hn0 hp
  have ht := (Nat.pow_lt_pow_left hl' (by omega : q ≠ 0)).trans_le
    (show (z^(2400-v))^q ≤ (n^p)^(2400-v) by
      rw [← pow_mul, Nat.mul_comm (2400-v), pow_mul]
      exact Nat.pow_le_pow_left hz _)
  rw [← pow_mul, ← pow_mul, Nat.mul_comm (u-1)] at ht
  exact (not_le_of_gt ht) (Nat.pow_le_pow_right hn0 hcost)

private def shared (n m p : ℕ) := p ^ min (depth n 7 p) (depth m 7 p)

private theorem shared_eq (n m : ℕ) {p : ℕ} (hp : p.Prime) :
    shared n m p = min (top n 7 p) (top m 7 p) := by
  unfold shared top
  rcases le_total (depth n 7 p) (depth m 7 p) with e | e
  · rw [min_eq_left e, min_eq_left (Nat.pow_le_pow_right hp.pos e)]
  · rw [min_eq_right e, min_eq_right (Nat.pow_le_pow_right hp.pos e)]

private def aligned (d x y : ℕ) := d = y-x ∨ d = y+x

private theorem shared_dvd {n m p x y d : ℕ}
    (hn : top n 7 p ∣ x) (hm : top m 7 p ∣ y) (hd : aligned d x y) :
    shared n m p ∣ d := by
  have hx : shared n m p ∣ x := (pow_dvd_pow _ (min_le_left _ _)).trans hn
  have hy : shared n m p ∣ y := (pow_dvd_pow _ (min_le_right _ _)).trans hm
  rcases hd with rfl | rfl
  · exact Nat.dvd_sub hy hx
  · exact dvd_add hy hx

set_option maxHeartbeats 2000000 in
private theorem align {n m : ℕ} (hn : 7 < n) (hnm : n < m)
    (h : (n%8,n%9,n%25) ∈ tags) (k : (m%8,m%9,m%25) ∈ tags) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2*m ∧ aligned d (n-n%8) (m-m%8) ∧
      aligned d (n-n%25) (m-m%25) ∧ (n%2 = m%2 → aligned d (n-n%9) (m-m%9)) := by
  have small : ∀ t ∈ tags, t.1 ≤ 2 ∧ (t.2.1 = 0 ∨ t.2.1 = 2) ∧ t.2.2 ≤ 2 := by decide +kernel
  have table : ∀ a ∈ tags, ∀ b ∈ tags,
      (a.1%2 = b.1%2 → a = b ∨
        (a.1+b.1 = 2 ∧ a.2.1+b.2.1 = 2 ∧ a.2.2+b.2.2 = 2)) ∧
      (a.1%2 ≠ b.1%2 → a.1+b.1 = a.2.2+b.2.2 ∨
        (a.1+b.2.2 = b.1+a.2.2 ∧ b.1 ≤ a.1+1)) := by decide +kernel
  have ha := small _ h
  have hb := small _ k
  have ht := table _ h _ k
  dsimp only at ha hb ht
  have hgap : n+1 < m := by omega
  have h8 : n%8 ≤ 2 := ha.1
  have k8 : m%8 ≤ 2 := hb.1
  have h9 : n%9 ≤ 2 := by omega
  have k9 : m%9 ≤ 2 := by omega
  have h25 : n%25 ≤ 2 := ha.2.2
  have k25 : m%25 ≤ 2 := hb.2.2
  clear ha hb small table h k
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8), Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)] at ht
  by_cases he : n%2 = m%2
  · rcases ht.1 he with eq | eq
    · simp only [Prod.mk.injEq] at eq
      refine ⟨m-n, by omega, by omega, Or.inl ?_, Or.inl ?_, fun _ => Or.inl ?_⟩ <;> omega
    · refine ⟨m+n-2, by omega, by omega, Or.inr ?_, Or.inr ?_, fun _ => Or.inr ?_⟩ <;> omega
  · rcases ht.2 he with eq | eq
    · refine ⟨(m-m%8)+(n-n%8), by omega, by omega, Or.inr rfl, Or.inr ?_, fun e => (he e).elim⟩
      omega
    · refine ⟨(m-m%8)-(n-n%8), ?_, by omega, Or.inl rfl, Or.inl ?_, fun e => (he e).elim⟩ <;>
        omega

private theorem overlap {n m : ℕ} (hn : Bad n) (hm : Bad m) (hnm : n < m) :
    shared n m 2 * shared n m 5 ≤ 2*m ∧
      (n%2 = m%2 → shared n m 2 * shared n m 3 * shared n m 5 ≤ 2*m) := by
  have hl := floor_of_bad hn
  obtain ⟨j,hj,hjn,hb⟩ := hn
  obtain ⟨i,hi,him,hc⟩ := hm
  obtain ⟨tn,n₂,n₃,n₅⟩ := pattern hj hjn hb
  obtain ⟨tm,m₂,m₃,m₅⟩ := pattern hi him hc
  obtain ⟨d,hd,hu,e₂,e₅,e₃⟩ := align (by omega) hnm tn tm
  have d₂ := shared_dvd n₂ m₂ e₂
  have d₅ := shared_dvd n₅ m₅ e₅
  have h23 : (shared n m 2).Coprime (shared n m 3) := (by decide : Nat.Coprime 2 3).pow _ _
  have h25 : (shared n m 2).Coprime (shared n m 5) := (by decide : Nat.Coprime 2 5).pow _ _
  have h35 : (shared n m 3).Coprime (shared n m 5) := (by decide : Nat.Coprime 3 5).pow _ _
  refine ⟨(Nat.le_of_dvd hd (h25.mul_dvd_of_dvd_of_dvd d₂ d₅)).trans hu, ?_⟩
  intro he
  have d₃ := shared_dvd n₃ m₃ (e₃ he)
  exact (Nat.le_of_dvd hd ((h25.mul_left h35).mul_dvd_of_dvd_of_dvd
    (h23.mul_dvd_of_dvd_of_dvd d₂ d₃) d₅)).trans hu

private theorem overlap23 {n m : ℕ} (hn : Bad n) (hm : Bad m) (he : 4*n < m) :
    shared n m 2 * shared n m 3 ≤ 4*m := by
  have hl := floor_of_bad hn
  obtain ⟨j,hj,hjn,hb⟩ := hn
  obtain ⟨i,hi,him,hc⟩ := hm
  obtain ⟨tn,n₂,n₃,_⟩ := pattern hj hjn hb
  obtain ⟨tm,m₂,m₃,_⟩ := pattern hi him hc
  have small : ∀ t ∈ tags, t.1 ≤ 2 ∧ t.2.1 ≤ 2 ∧ t.1 ≠ t.2.1 := by decide +kernel
  obtain ⟨a,b,hne⟩ := small _ tn
  obtain ⟨c,d,_⟩ := small _ tm
  have h₂ : shared n m 2 ∣ n-n%8 := (pow_dvd_pow _ (min_le_left _ _)).trans n₂
  have h₃ : shared n m 3 ∣ n-n%9 := (pow_dvd_pow _ (min_le_left _ _)).trans n₃
  have k₂ : shared n m 2 ∣ m-m%8 := (pow_dvd_pow _ (min_le_right _ _)).trans m₂
  have k₃ : shared n m 3 ∣ m-m%9 := (pow_dvd_pow _ (min_le_right _ _)).trans m₃
  exact determinant_bound (by omega) he a b c d hne (Nat.mul_dvd_mul h₂ k₃)
    (by rw [mul_comm (n-n%9)]; exact Nat.mul_dvd_mul k₂ h₃)

/-- First separate the rows by a constant factor, so that the determinant is nonzero. -/
private theorem fourfold {n m : ℕ} (hn : Bad n) (hm : Bad m) (hnm : n < m) : 4*n < m := by
  have h := floor_of_bad hn
  have hd := (overlap hn hm hnm).1
  rw [shared_eq _ _ Nat.prime_two, shared_eq _ _ (by decide : Nat.Prime 5)] at hd
  have low {x y k : ℕ} (hx : n^k < x^2400) (hy : m^k < y^2400) :
      n^k < (min x y)^2400 := by
    rcases min_choice x y with e|e <;> rw [e]
    · exact hx
    · exact (Nat.pow_le_pow_left hnm.le _).trans_lt hy
  have ha := powers hn
  have hb := powers hm
  have hh := combine (by omega : 0 < n) (by decide : 2401 ≤ 1533+1205)
    (low ha.two hb.two) (low ha.five hb.five)
  by_contra! hle
  have hf := hh.trans_le (Nat.pow_le_pow_left (hd.trans (by omega : 2*m ≤ 8*n)) _)
  rw [show 2401 = 1+2400 by decide, pow_add, pow_one, mul_pow] at hf
  have hc : 8^2400 ≤ n := by
    rw [show 8 = 2^3 by decide, ← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by decide : 3*2400 ≤ 524288)).trans h
  exact (not_le_of_gt hf) (Nat.mul_le_mul_right _ hc)

/-- Rows of equal parity have the same middle prime, with possibly reversed endpoints. -/
theorem gap_same_parity {n m : ℕ} (hn : Bad n) (hm : Bad m) (hnm : n < m)
    (he : n%2 = m%2) : n^21 < (m-n)^10 := by
  have h := floor_of_bad hn
  have hd := (overlap hn hm hnm).2 he
  rw [shared_eq _ _ Nat.prime_two, shared_eq _ _ Nat.prime_three,
    shared_eq _ _ (by decide : Nat.Prime 5)] at hd
  have hd4 := hd.trans (by omega : 2*m ≤ 4*m)
  rcases mixed_three (by omega) hnm (powers hn) (powers hm) with hx | hx
  · exact far (v := 0) (u := 5098) h hnm hd4 (by simpa using hx)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact far h hnm hd4 hx (by decide) (by decide) (by decide) (by decide) (by decide)

/-- All orders, including two different middle primes. -/
theorem gap_all {n m : ℕ} (hn : Bad n) (hm : Bad m) (hnm : n < m) :
    n^5 < (m-n)^4 := by
  have h := floor_of_bad hn
  have h0 : 0 < n := by omega
  have a := powers hn
  have b := powers hm
  have hz := (overlap hn hm hnm).1
  have hy := overlap23 hn hm (fourfold hn hm hnm)
  rw [shared_eq _ _ Nat.prime_two, shared_eq _ _ (by decide : Nat.Prime 5)] at hz
  rw [shared_eq _ _ Nat.prime_two, shared_eq _ _ Nat.prime_three] at hy
  have mixed {x y : ℕ} (hx : n^1533 < x^2400) (hy : m^1205 < y^2400)
      (hd : x*y ≤ 4*m) : n^5 < (m-n)^4 := by
    have hp := Nat.mul_lt_mul_of_lt_of_lt hx hy
    rw [← mul_pow] at hp
    exact far h hnm hd hp (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases min_choice (top n 7 2) (top m 7 2) with e|e <;> rw [e] at hz hy
  · rcases min_choice (top n 7 5) (top m 7 5) with f|f <;> rw [f] at hz
    · rcases min_choice (top n 7 3) (top m 7 3) with g|g <;> rw [g] at hy
      · have hh : n^3001 < (4*m)^2400 := by
          by_contra! he
          have hy' := (Nat.pow_le_pow_left hy 2400).trans he
          have hz' := (Nat.pow_le_pow_left (hz.trans (by omega : 2*m ≤ 4*m)) 2400).trans he
          have hl := combine h0 (by decide : 3001+3001 ≤ 5098+1533) a.xyz a.two
          rw [pow_add, mul_assoc (top n 7 2 * top n 7 3), mul_comm (top n 7 5), mul_pow] at hl
          exact (not_le_of_gt hl) (Nat.mul_le_mul hy' hz')
        exact far (v:=0) (u:=3001) h hnm le_rfl (by simpa using hh)
          (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact mixed a.two b.three hy
    · exact mixed a.two b.five (hz.trans (by omega))
  · have h5 : n^1205 < (min (top n 7 5) (top m 7 5))^2400 := by
      rcases min_choice (top n 7 5) (top m 7 5) with f|f <;> rw [f]
      · exact a.five
      · exact (Nat.pow_le_pow_left hnm.le _).trans_lt b.five
    have hh := Nat.mul_lt_mul_of_lt_of_lt h5 b.two
    rw [← mul_pow, mul_comm _ (top m 7 2)] at hh
    exact far h hnm (hz.trans (by omega : 2*m ≤ 4*m)) hh
      (by decide) (by decide) (by decide) (by decide) (by decide)

end Erdos699.Seven
