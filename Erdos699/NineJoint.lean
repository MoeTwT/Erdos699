module

public import Erdos699.SevenJointPade
import all Erdos699.SevenJointPade
import Mathlib.Tactic.Linarith

/-!
# Truncated joint bounds for pairs and products of two factors

The two sides can be single terms, squares, or products. Equal position
sums cancel the linear terms of the two quadratic products. The Padé
estimate allows equality of the products, so a collision does not
require any extra side condition.
-/

@[expose] public section
namespace Erdos699.Peaks.Nine
open Slots Erdos699.Seven.JointPade

/-- An upper exponent, rounded to the next multiple of 1/d. -/
def levelAt (i d n p : ℕ) := Nat.clog n (top n i p ^ d)

abbrev level (d n p : ℕ) := levelAt 9 d n p

def low (i d n p : ℕ) := levelAt i d n p - 1

theorem levelAt_max {n i : ℕ} (hi : 1 ≤ i) (hn : i ≤ n) (d p : ℕ) :
    levelAt i d n p ≤ d := by
  obtain ⟨t,ht,hd⟩ := locate hi n p
  exact Nat.clog_le_of_le_pow
    (Nat.pow_le_pow_left ((Nat.le_of_dvd (by omega : 0 < n-t) hd).trans (Nat.sub_le _ _)) _)

theorem level_max {n : ℕ} (hn : 9 ≤ n) (d p : ℕ) : level d n p ≤ d :=
  levelAt_max (by decide) hn d p

theorem low_pow (i d n : ℕ) {p : ℕ} (hp : 0 < p) :
    n ^ low i d n p ≤ top n i p ^ d := by
  unfold low
  by_cases h : 0 < levelAt i d n p
  · exact (Nat.pow_lt_of_lt_clog (show levelAt i d n p - 1 < levelAt i d n p by omega)).le
  rw [show levelAt i d n p = 0 by omega, Nat.zero_sub, pow_zero]
  exact pow_pos (pow_pos hp _) _

/-- The seed power on one side, with multiplicity in the row product
    determined by the shape of the side. -/
inductive Side where
  | one (c : Cost)
  | square (c : Cost)
  | two (a b : Cost)

namespace Side

def degree : Side → ℕ
  | .one _ => 1
  | _ => 2

def first : Side → ℕ
  | .one c | .square c | .two c _ => c.p

def last : Side → ℕ
  | .one c | .square c | .two _ c => c.p

def shift (s : Side) (pos : ℕ → ℕ) := pos s.first + pos s.last

def base : Side → ℕ
  | .one c | .square c => c.base
  | .two a b => a.base * b.base

def cap : Side → ℕ
  | .one c | .square c => c.cap
  | .two a b => a.cap + b.cap

def value (L : ℕ → ℕ) : Side → ℕ
  | .one c => min (L c.p) c.cap
  | .square c => min (2 * L c.p) c.cap
  | .two a b => min (L a.p) a.cap + min (L b.p) b.cap

def ok (H e dg : ℕ) : Side → Prop
  | .one c | .square c => c.ok H e dg
  | .two a b => a.ok H e dg ∧ b.ok H e dg

instance (H e dg : ℕ) (s : Side) : Decidable (s.ok H e dg) := by
  cases s <;> unfold ok <;> infer_instance

private def term (s : Side) (n : ℕ) (pos : ℕ → ℕ) :=
  if s.degree = 1 then n - pos s.first else (n - pos s.first) * (n - pos s.last)

private theorem bounds {n i : ℕ} {pos : ℕ → ℕ} (s : Side) (hn : i ≤ n)
    (ht : ∀ p, pos p < i) : 0 < s.term n pos ∧ s.term n pos ≤ n ^ s.degree := by
  have h₁ := ht s.first
  have h₂ := ht s.last
  unfold term
  split
  · rename_i he
    rw [he, pow_one]
    omega
  · rename_i he
    have hh : s.degree = 2 := by cases s <;> simp_all only [degree]
    rw [hh, sq]
    exact ⟨Nat.mul_pos (by omega) (by omega), Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..)⟩

private theorem contributes {i n H K e d g w k : ℕ} {c : Cost}
    (hn : 0 < n) (hH : 0 < H) (hK : 0 < K) (hk : H^k ≤ K*n^g) (hc : c.ok H e (d*g)) :
    ∃ R : ℕ, Supply H K k (d*g) (min (w * low i d n c.p) c.cap) c.cap R ∧
      R ∣ c.base^(e*(k+1)+1) ∧ R ∣ top n i c.p ^ w := by
  obtain ⟨hp,hf⟩ := hc
  have hfull := Erdos699.Seven.Bits.le_of_test hf
  let m := e*(k+1)+1
  have h₁ : Supply H K k (d*g) (min (w * low i d n c.p) c.cap) c.cap (c.base^m) := by
    unfold Supply
    calc
      _ ≤ (H^k)^c.cap := Nat.pow_le_pow_right (pow_pos hH _) (min_le_right _ _)
      _ = (H^c.cap)^k := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ ((c.base^e)^(d*g))^k := Nat.pow_le_pow_left hfull _
      _ = (c.base^(e*k))^(d*g) := by rw [pow_mul c.base, ← pow_mul, Nat.mul_comm _ k, pow_mul]
      _ ≤ (c.base^m)^(d*g) := by
        apply Nat.pow_le_pow_left
        apply Nat.pow_le_pow_right (show 0 < c.base from pow_pos hp _)
        unfold m
        rw [Nat.mul_succ]
        omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos hK _)
  have h₂ : Supply H K k (d*g) (min (w * low i d n c.p) c.cap) c.cap (top n i c.p^w) := by
    have hl := low_pow i d n hp
    unfold Supply
    calc
      _ ≤ (K*n^g)^(min (w * low i d n c.p) c.cap) := Nat.pow_le_pow_left hk _
      _ = (n^g)^(min (w * low i d n c.p) c.cap) * K^(min (w * low i d n c.p) c.cap) := by rw [mul_pow, Nat.mul_comm]
      _ ≤ (top n i c.p^w)^(d*g) * K^c.cap := by
        refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hK (min_le_right _ _))
        apply (Nat.pow_le_pow_right (pow_pos hn g) (show min (w * low i d n c.p) c.cap ≤ w*low i d n c.p
          from min_le_left _ _)).trans
        rw [← pow_mul, show g*(w*low i d n c.p) = low i d n c.p*(w*g) by ring,
            pow_mul]
        apply (Nat.pow_le_pow_left hl _).trans
        rw [← pow_mul, ← pow_mul, show d*(w*g) = w*(d*g) by ring]
  change ∃ R : ℕ, Supply H K k (d*g) (min (w * low i d n c.p) c.cap) c.cap R ∧
    R ∣ c.base^m ∧ R ∣ top n i c.p ^ w
  rw [Cost.base, ← pow_mul, top, ← pow_mul]
  rw [Cost.base, ← pow_mul] at h₁
  rw [top, ← pow_mul] at h₂
  rcases le_total (c.u*m) (depth n i c.p*w) with h | h
  · exact ⟨_,h₁,dvd_refl _,pow_dvd_pow _ h⟩
  · exact ⟨_,h₂,pow_dvd_pow _ h,dvd_refl _⟩

private theorem produce {r : Seed} {i d g h P Q caps n e : ℕ} {s : Side}
    {pos : ℕ → ℕ} (hn : 0 < n) (hd : ∀ p, top n i p ∣ n - pos p)
    (hr : r.numeric d g h P Q caps) (hs : s.ok r.H e (d*g)) :
    ∃ R : ℕ, Supply r.H r.K (r.idx n g) (d*g) (s.value (low i d n)) s.cap R ∧
      R ∣ s.base^(e*(r.idx n g+1)+1) ∧ R ∣ s.term n pos := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hh,_,_,_,_,_,_,hk,_⟩ := hr
  have hlog : r.H^(r.idx n g) ≤ r.K*n^g :=
    Nat.pow_log_le_self r.H (Nat.mul_pos hk (pow_pos hn g)).ne'
  have give := fun {c : Cost} (w : ℕ) (hc : c.ok r.H e (d*g)) =>
    contributes (i := i) (w := w) hn (by omega) hk hlog hc
  cases s with
  | one c =>
    obtain ⟨R,hm,hA,hX⟩ := give 1 hs
    rw [one_mul] at hm
    rw [pow_one] at hX
    exact ⟨R,hm,hA,hX.trans (hd _)⟩
  | square c =>
    obtain ⟨R,hm,hA,hX⟩ := give 2 hs
    rw [sq] at hX
    exact ⟨R,hm,hA,hX.trans (mul_dvd_mul (hd _) (hd _))⟩
  | two a b =>
    obtain ⟨R,hm,hA,hX⟩ := give 1 hs.1
    obtain ⟨S,hn,hB,hY⟩ := give 1 hs.2
    rw [one_mul] at hm hn
    rw [pow_one] at hX hY
    refine ⟨R*S,hm.mul hn,?_,mul_dvd_mul (hX.trans (hd _)) (hY.trans (hd _))⟩
    rw [base, mul_pow]
    exact mul_dvd_mul hA hB

end Side

/-- The sum of the two shifts determines the linear term.
    For shifts at most eleven the worst gap is at most 121/4. -/
private theorem product_bound {n a b c e : ℕ} (ha : a < n) (hb : b < n)
    (hc : c < n) (he : e < n) (hc' : c < 12) (he' : e < 12) (hs : a+b = c+e) :
    (n-a)*(n-b) ≤ (n-c)*(n-e)+33 := by
  have hh : (a : ℤ) + b = c + (e : ℤ) := by omega
  have hgap : 0 ≤ (11 + (c : ℤ) - e) * (11 + (e : ℤ) - c) := mul_nonneg (by omega) (by omega)
  apply Int.ofNat_le.mp
  push_cast [Nat.cast_sub ha.le, Nat.cast_sub hb.le, Nat.cast_sub hc.le, Nat.cast_sub he.le]
  nlinarith only [hgap, sq_nonneg ((a : ℤ)-b), congrArg (fun x => x^2) hh,
    congrArg (fun x => (n : ℤ)*x) hh]

structure Joint where
  seed : Seed
  left : Side
  right : Side

namespace Joint

def numeric (r : Joint) (d h : ℕ) : Prop :=
  r.left.degree = r.right.degree ∧
  r.seed.numeric d r.left.degree h r.left.base r.right.base (r.left.cap+r.right.cap) ∧
  r.left.ok r.seed.H (r.seed.x+r.seed.z) (d*r.left.degree) ∧
  r.right.ok r.seed.H (r.seed.x+r.seed.y) (d*r.left.degree)

instance (r : Joint) (d h : ℕ) : Decidable (r.numeric d h) := by
  unfold numeric
  infer_instance

def applicable (r : Joint) (pos : ℕ → ℕ) : Prop :=
  r.left.degree = 1 ∨ r.left.shift pos = r.right.shift pos

instance (r : Joint) (pos : ℕ → ℕ) : Decidable (r.applicable pos) := by
  unfold applicable
  infer_instance

def holds (r : Joint) (L : ℕ → ℕ) : Prop :=
  r.left.value L + r.right.value L < r.seed.C

private theorem distance {n i : ℕ} {pos : ℕ → ℕ} {a b : Side}
    (hi : i ≤ 12) (hn : i ≤ n) (ht : ∀ p, pos p < i)
    (he : a.degree = b.degree) (ha : a.degree = 1 ∨ a.shift pos = b.shift pos) :
    a.term n pos ≤ b.term n pos + 33 := by
  unfold Side.term
  rw [← he]
  split
  · have := ht b.first
    omega
  · rename_i hne
    exact product_bound (lt_of_lt_of_le (ht _) hn) (lt_of_lt_of_le (ht _) hn)
      (lt_of_lt_of_le (ht _) hn) (lt_of_lt_of_le (ht _) hn)
      (lt_of_lt_of_le (ht _) hi) (lt_of_lt_of_le (ht _) hi) (ha.resolve_left hne)

theorem soundAt {n i d h : ℕ} {pos : ℕ → ℕ} (r : Joint) (hn : 2^h ≤ n)
    (hi : i ≤ 12) (hni : i ≤ n) (ht : ∀ p, pos p < i)
    (hd : ∀ p, top n i p ∣ n - pos p) (hr : r.numeric d h)
    (hc : r.seed.common) (ha : r.applicable pos) : r.holds (low i d n) := by
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  obtain ⟨he,hs,hl,hr⟩ := hr
  obtain ⟨R,hR,hA,hX⟩ := Side.produce hn' hd hs hl
  obtain ⟨S,hS,hB,hY⟩ := Side.produce hn' hd hs hr
  obtain ⟨hy,hyn⟩ := r.right.bounds hni ht
  rw [← he] at hyn
  have ha' : r.right.degree = 1 ∨ r.right.shift pos = r.left.shift pos :=
    ha.imp (fun h => he.symm.trans h) Eq.symm
  exact Seed.separate hn hs hc hy hyn (distance hi hni ht he ha) (distance hi hni ht he.symm ha')
    (hR.mul hS) hA hB hX hY

theorem sound {n d h : ℕ} {pos : ℕ → ℕ} (r : Joint) (hn : 2^h ≤ n)
    (hn9 : 9 ≤ n) (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n - pos p)
    (hr : r.numeric d h) (hc : r.seed.common) (ha : r.applicable pos) :
    r.left.value (fun p => level d n p - 1) +
      r.right.value (fun p => level d n p - 1) < r.seed.C :=
  r.soundAt hn (by decide) hn9 ht hd hr hc ha

end Joint
end Erdos699.Peaks.Nine
