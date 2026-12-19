module

public import Erdos699.CubicNeighbors
public import Mathlib.Tactic.Primality.Lucas

/-!
# Short certificates for the cubic valuation sieve

Every record filters an entire row. A large factor in either neighbour
contradicts the group bounds. For the other rows we lift the two allowed
residues, starting with a divisor of the column. All prime, projector and
coverage conditions are proved in Lean. No primality assertion is imported.
-/

@[expose] public section
namespace Erdos699I3.Sieve

open Mathlib.Tactic.Primality

def trial (p : ℕ) : Bool :=
  let b := if p ≤ 256 then 16 else if p ≤ 65536 then 256 else 4096
  let k := if p ≤ 16 then p.sqrt else b
  2 ≤ p && p < (k + 1)^2 && p.gcd k.factorial == 1

theorem trial_sound {p : ℕ} (h : trial p = true) : p.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  generalize (if p ≤ 16 then p.sqrt else
      if p ≤ 256 then 16 else if p ≤ 65536 then 256 else 4096) = k at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1, ?_⟩
  intro m hm hmp hd
  have hs := Nat.sqrt_lt'.mpr h.1.2
  have hm' : m ≤ k := by omega
  have hx := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) hm')
  rw [h.2] at hx
  exact (by omega : m ≠ 1) (Nat.dvd_one.mp hx)

inductive PrimeCert where
  | s (p : ℕ)
  | l (p a : ℕ) (f : List (PrimeCert × ℕ))

namespace PrimeCert

def num : PrimeCert → ℕ
  | .s p | .l p _ _ => p

def ok : ℕ → PrimeCert → Bool
  | _, .s p => trial p
  | 0, .l .. => false
  | k + 1, .l p a f =>
    lucasCheck p a (f.map fun y => (y.1.num, y.2)) && f.all (fun y => y.1.ok k)

theorem sound {k : ℕ} (c : PrimeCert) (h : c.ok k = true) : c.num.Prime := by
  induction k generalizing c with
  | zero =>
    cases c with
    | s p => exact trial_sound h
    | l p a f => contradiction
  | succ k ih =>
    cases c with
    | s p => exact trial_sound h
    | l p a f =>
      simp only [ok, Bool.and_eq_true, List.all_eq_true] at h
      apply prime_of_lucasCheck _ h.1
      intro z hz
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
      exact ih u.1 (h.2 _ hu)

end PrimeCert

/-- A certificate for one prime power, and a proposed inverse of the
current modulus modulo this power. -/
abbrev Step := PrimeCert × ℕ × ℕ

def power (w : Step) : ℕ := w.1.num ^ w.2.1

/-- A short proof that the initial row modulus divides three times the column. -/
theorem start {n j u : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hu : u ∣ n) (ho : Odd u) : u ∣ 3 * j := by
  have h0 : cpart n ∣ j := by
    simpa using cpart_dvd_prod (k := 0) (by omega) (by omega) (show j ≤ n by omega) hg
  have hd : u ∣ 3 ^ e3 n * cpart n := by
    apply ((Nat.coprime_two_right.mpr ho).pow_right (n.factorization 2)).dvd_of_dvd_mul_left
    rwa [← mul_assoc, decomp]
  have ht : 3 ^ e3 n ∣ 3 := by rcases e3_cases n with he | he <;> simp [he]
  exact hd.trans (Nat.mul_dvd_mul ht h0)

private theorem binary {p k j : ℕ} (hp : p.Prime) (hj : 3 < j)
    (hd : p ^ k ∣ 3 * (j * (j - 1))) :
    3 * j ≡ 0 [MOD p ^ k] ∨ 3 * j ≡ 3 [MOD p ^ k] := by
  by_cases h : p ∣ j
  · have hc : p.Coprime (j - 1) := by
      apply Nat.Coprime.of_dvd_left h
      rw [Nat.coprime_self_sub_right (by omega)]
      exact Nat.coprime_one_right _
    rw [← mul_assoc] at hd
    exact .inl (Nat.modEq_zero_iff_dvd.mpr ((hc.pow_left k).dvd_of_dvd_mul_right hd))
  · right
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (by omega : 3 ≤ 3 * j)).mpr
    rw [show 3 * j - 3 = 3 * (j - 1) by omega]
    rw [← mul_assoc, mul_right_comm] at hd
    exact ((hp.coprime_iff_not_dvd.mpr h).pow_left k).dvd_of_dvd_mul_right hd

/-- The canonical representative carrying the old residue x and the new residue a. -/
def lift (m q x b a : ℕ) : ℕ := (x + m * b * (q - x % q + a)) % (m * q)

private theorem lift_sound {m q x b a J : ℕ} (hq : 1 < q)
    (hb : m * b % q = 1) (hx : J ≡ x [MOD m]) (ha : J ≡ a [MOD q]) :
    J ≡ lift m q x b a [MOD m * q] := by
  have ht : m * b ≡ 1 [MOD q] := by
    unfold Nat.ModEq
    rwa [Nat.mod_eq_of_lt hq]
  apply Nat.ModEq.trans _ (Nat.mod_modEq _ _).symm
  apply (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_of_mul_modEq_one b ht)).mp
  constructor
  · rw [mul_assoc, Nat.modEq_add_modulus_mul_iff]
    exact hx
  · have hs : x ≡ x % q [MOD q] := (Nat.mod_modEq x q).symm
    have h := hs.add (ht.mul_right (q - x % q + a))
    rw [one_mul, ← add_assoc, Nat.add_sub_of_le (Nat.mod_lt x (by omega : 0 < q)).le] at h
    apply ha.trans
    apply Nat.ModEq.trans _ h.symm
    unfold Nat.ModEq
    rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]

def excluded (n u J : ℕ) : Bool :=
  let j := J / 3
  J % 3 != 0 || 2*j > n || j ≤ 3 ||
    j * (j - 1) * (j - 2) % (u * (n - 1) * (n - 2)) != 0

private theorem live {n u j : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (ht : u * (n - 1) * (n - 2) ∣ j * (j - 1) * (j - 2)) :
    excluded n u (3 * j) = false := by
  simp [excluded, Nat.mul_div_cancel_left _ (by decide : 0 < 3), hjn,
    Nat.not_le.mpr hj, Nat.dvd_iff_mod_eq_zero.mp ht]

def tree (n u : ℕ) : List Step → ℕ → ℕ → Bool
  | [], m, x => 3 * n < 4 * m && excluded n u x && excluded n u (x + m)
  | w :: ws, m, x =>
    let q := power w
    w.1.ok 16 && 1 < q && (n - 1) % q == 0 && (m * w.2.2) % q == 1 &&
    tree n u ws (m * q) (lift m q x w.2.2 0) &&
    tree n u ws (m * q) (lift m q x w.2.2 3)

private theorem tree_sound {n u j : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (h1 : n - 1 ∣ 3 * (j * (j - 1)))
    (ht : u * (n - 1) * (n - 2) ∣ j * (j - 1) * (j - 2))
    (ws : List Step) {m x : ℕ} (hx : x < m) (hr : 3 * j ≡ x [MOD m])
    (hc : tree n u ws m x = true) : False := by
  induction ws generalizing m x with
  | nil =>
    simp only [tree, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hh := hc.1.1
    have hJ : 3 * j % m = x := by
      unfold Nat.ModEq at hr
      rwa [Nat.mod_eq_of_lt hx] at hr
    have hd := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr
      (show 3 * j < 2 * m by omega)
    have hm := Nat.mod_add_div (3 * j) m
    rw [hJ] at hm
    have h0 := live hj hjn ht
    interval_cases h : 3 * j / m
    · rw [mul_zero, add_zero] at hm
      rw [← hm, hc.1.2] at h0
      contradiction
    · rw [mul_one] at hm
      rw [← hm, hc.2] at h0
      contradiction
  | cons w ws ih =>
    simp only [tree, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨hp,hq⟩, hd⟩, hb⟩, hl⟩, hh⟩ := hc
    have hmul := Nat.mul_pos (by omega : 0 < m) (by omega : 0 < power w)
    have hdiv : power w ∣ n - 1 := Nat.dvd_iff_mod_eq_zero.mpr hd
    rcases binary (w.1.sound hp) hj (hdiv.trans h1) with h | h
    · exact ih (Nat.mod_lt _ hmul) (lift_sound hq hb hr h) hl
    · exact ih (Nat.mod_lt _ hmul) (lift_sound hq hb hr h) hh

inductive Row where
  | f (p : PrimeCert) (k : ℕ)
  | s (p : PrimeCert) (k : ℕ)
  | t (ws : List Step)

def check (n u : ℕ) : Row → Bool
  | .f p k =>
    p.ok 16 && (n-1) % p.num^k == 0 && 4*n^4 ≤ 27*u^2*(p.num^k)^6
  | .s p k =>
    p.ok 16 && ((n-2)/2) % p.num^k == 0 &&
      (2*n ≤ (p.num^k)^2 || (3 < u && n ≤ (p.num^k)^2))
  | .t ws => tree n u ws u 0

theorem check_sound {n j u : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hu : u ∣ n) (ho : Odd u) (r : Row) (hc : check n u r = true) : False := by
  cases r with
  | f p k =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    exact (i3_first_power hj hjn hg hu ho (p.sound hc.1.1)
      (Nat.dvd_iff_mod_eq_zero.mpr hc.1.2)).not_ge hc.2
  | s p k =>
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨hl, he⟩ := i3_second_power hj hjn hg hu ho (p.sound hc.1.1)
      (Nat.dvd_iff_mod_eq_zero.mpr hc.1.2)
    rcases hc.2 with h | ⟨h, hh⟩
    · exact hl.not_ge h
    · have := (he hh).1
      omega
  | t ws =>
    obtain ⟨h4, -, h1, -⟩ := i3_constraints hj hjn hg
    exact tree_sound hj hjn h1 (i3_transfer hj.le (by omega) h4 hg hu ho) ws
      (Nat.pos_of_dvd_of_pos hu (by omega))
      (Nat.modEq_zero_iff_dvd.mpr (start hj hjn hg hu ho)) hc

def block (h : ℕ) : ℕ → List Row → Bool
  | _, [] => true
  | u, r :: rs => check (2 ^ h * u) u r && block h (u + 2) rs

def ok (h a b : ℕ) (rs : List Row) : Bool :=
  a % 2 == 1 && a + 2 * rs.length == b && block h a rs

/-- This is an exclusion for all columns j in a strip of odd cofactors. -/
def Strip (h a b : ℕ) : Prop :=
  ∀ n j u : ℕ, n = 2^h * u → a ≤ u → u < b → Odd u → 3 < j → 2*j ≤ n →
    (∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) → False

theorem strip {h a b : ℕ} (rs : List Row) (hc : ok h a b rs = true) : Strip h a b := by
  intro n j u hn hau hub ho hj hjn hg
  simp only [ok, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨ha, rfl⟩, hb⟩ := hc
  have hou := Nat.odd_iff.mp ho
  induction rs generalizing a with
  | nil => simp at hub; omega
  | cons r rs ih =>
    simp only [List.length_cons] at hub
    simp only [block, Bool.and_eq_true] at hb
    rcases eq_or_ne a u with h | h
    · subst a
      rw [hn] at hg hjn
      exact check_sound hj hjn hg (Nat.dvd_mul_left u _) ho r hb.1
    · exact ih (a := a + 2) (by omega) hb.2 (by omega) (by omega)

theorem Strip.join {h a b c : ℕ} (x : Strip h a b) (y : Strip h b c) : Strip h a c := by
  intro n j u hn hau huc ho hj hjn hg
  rcases lt_or_ge u b with hub | hub
  · exact x n j u hn hau hub ho hj hjn hg
  · exact y n j u hn hub huc ho hj hjn hg

/-- If the analytic cofactor bound or the row bound stops before b,
the strip closes this entire level up to R, with no restriction when R = 0. -/
def Clear (h R : ℕ) : Prop :=
  ∀ n j u : ℕ, n = 2^h * u → Odd u → (R = 0 ∨ n ≤ R) → 3 < j → 2*j ≤ n →
    (∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) → False

theorem finish {h R b : ℕ} (s : Strip h 1 b)
    (hb : 27 * 2^h ≤ 127*b^3 ∨ (0 < R ∧ R < 2^h * b)) : Clear h R := by
  intro n j u hn ho hr hj hjn hg
  have hu : u ∣ n := hn ▸ Nat.dvd_mul_left u (2 ^ h)
  have hu0 := Nat.pos_of_dvd_of_pos hu (by omega)
  refine s n j u hn hu0 ?_ ho hj hjn hg
  by_contra! hx
  rcases hb with hb | ⟨hp,hb⟩
  · have he := i3_odd_ratio hj hjn hg hu ho
    rw [hn, pow_succ, ← mul_assoc, ← mul_assoc] at he
    have hl := Nat.lt_of_mul_lt_mul_right he
    exact hl.not_ge (hb.trans (Nat.mul_le_mul_left 127 (Nat.pow_le_pow_left hx 3)))
  · have := Nat.mul_le_mul_left (2 ^ h) hx
    omega

end Erdos699I3.Sieve
