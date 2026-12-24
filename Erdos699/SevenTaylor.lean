module

public import Erdos699.SlotPeak

/-!
# Integer Taylor certificates for the seventh column

A polynomial with nonnegative coefficients in x−8 and y−8 has an easy
height bound. Expanding at a grid point (s,t) supplies a power of every
common divisor of x−s and y−t. No division by factorials is required.
-/

@[expose] public section
namespace Erdos699.Seven.Jet
open Finset

/-- A term has exponents i,j and coefficient c, in that order. -/
structure Term where
  i : ℕ
  j : ℕ
  c : ℕ

def eval (L : List Term) (x y : ℕ) : ℕ :=
  (L.map fun w => w.c * ((x-8)^w.i * (y-8)^w.j)).sum

def weight (L : List Term) : ℕ := (L.map Term.c).sum

def degree (L : List Term) (D : ℕ) : Prop := ∀ w ∈ L, w.i+w.j ≤ D

def mono (s : ℤ) (r i : ℕ) : ℤ := s^(r-i) * (r.choose i : ℤ)

def jet (L : List Term) (s t : ℤ) (i j : ℕ) : ℤ :=
  (L.map fun w => (w.c:ℤ) * (mono s w.i i * mono t w.j j)).sum

def valid (L : List Term) (s t r : ℕ) : Bool :=
  (List.range r).all fun i => (List.range (r-i)).all fun j =>
    decide (jet L ((s:ℤ)-8) ((t:ℤ)-8) i j = 0)

theorem upper {L : List Term} {D x y n : ℕ} (hd : degree L D)
    (hx : x ≤ n) (hy : y ≤ n) (hn : 0 < n) :
    eval L x y ≤ weight L * n^D := by
  induction L with
  | nil => simp [eval, weight]
  | cons w L ih =>
    have he := hd w (by simp)
    have h := ih (fun v hv => hd v (List.mem_cons_of_mem _ hv))
    simp only [eval,weight,List.map_cons,List.sum_cons,add_mul] at h ⊢
    refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_) h
    apply le_trans _ (Nat.pow_le_pow_right hn he)
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)

private theorem expand {D k : ℕ} (hk : k ≤ D) (u s : ℤ) :
    (u+s)^k = ∑ i ∈ range (D+1), u^i * mono s k i := by
  rw [add_pow]
  simp only [mono, ← mul_assoc]
  apply sum_subset (range_mono (Nat.succ_le_succ hk))
  intro i _ hi
  rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega)]
  simp

private def evaluate (L : List Term) (x y : ℤ) : ℤ :=
  (L.map fun w => (w.c:ℤ) * (x^w.i * y^w.j)).sum

private theorem cast_eval {x y : ℕ} (hx : 8 ≤ x) (hy : 8 ≤ y) (L : List Term) :
    (eval L x y : ℤ) = evaluate L ((x:ℤ)-8) ((y:ℤ)-8) := by
  induction L with
  | nil => simp [eval,evaluate]
  | cons w L ih =>
    simp only [eval,evaluate,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_sub hx,Nat.cast_sub hy,Nat.cast_ofNat] at ih ⊢
    rw [ih]

private theorem expansion {L : List Term} {D : ℕ} (hd : degree L D) (u v s t : ℤ) :
    evaluate L (u+s) (v+t) =
      ∑ i ∈ range (D+1), ∑ j ∈ range (D+1), jet L s t i j * (u^i * v^j) := by
  induction L with
  | nil => simp [evaluate,jet]
  | cons w L ih =>
    have he := hd w (by simp)
    have h := ih (fun a ha => hd a (List.mem_cons_of_mem _ ha))
    simp only [evaluate,jet,List.map_cons,List.sum_cons,add_mul,sum_add_distrib] at h ⊢
    rw [h]
    congr 1
    rw [expand (by omega : w.i ≤ D), expand (by omega : w.j ≤ D)]
    simp only [sum_mul,mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring

theorem divides {L : List Term} {D x y s t q r : ℕ} (hd : degree L D)
    (hx : 8 ≤ x) (hy : 8 ≤ y) (hs : s ≡ x [MOD q]) (ht : t ≡ y [MOD q])
    (hv : valid L s t r = true) : q^r ∣ eval L x y := by
  have hxq := Nat.modEq_iff_dvd.mp hs
  have hyq := Nat.modEq_iff_dvd.mp ht
  simp only [valid,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hv
  rw [← Int.natCast_dvd_natCast, Nat.cast_pow, cast_eval hx hy,
    show (x:ℤ)-8 = (x-s : ℤ)+(s-8) by ring,
    show (y:ℤ)-8 = (y-t : ℤ)+(t-8) by ring, expansion hd]
  apply dvd_sum
  intro i _
  apply dvd_sum
  intro j _
  by_cases h : i+j < r
  · rw [hv i (by omega) j (by omega),zero_mul]
    exact dvd_zero _
  apply dvd_mul_of_dvd_right
  apply (pow_dvd_pow (q:ℤ) (by omega : r ≤ i+j)).trans
  rw [pow_add]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd hxq _) (pow_dvd_pow_of_dvd hyq _)

end Erdos699.Seven.Jet
