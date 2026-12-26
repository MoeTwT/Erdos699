module

public import Erdos699.SevenJetDenseDigits
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Compact digits for signed Taylor coefficients
-/

@[expose] public section
namespace Erdos699.Seven.Jet.Dense
open Finset

def bias (h : ℕ) (f : ℕ → ℤ) (i : ℕ) : ℕ := (f i + (2:ℤ)^h).toNat

private theorem bias_lt {h : ℕ} {f : ℕ → ℤ} (hf : ∀ i, (f i).natAbs < 2^h) (i : ℕ) :
    bias h f i < 2^(h+1) := by
  have he : (2:ℤ)^h = ↑((2:ℕ)^h) := by simp
  have := hf i
  rw [bias, he, pow_succ]
  omega

private theorem cast_digits (f : ℕ → ℤ) {h : ℕ} (hf : ∀ i, (f i).natAbs < 2^h)
    (k r : ℕ) :
    (digits k (bias h f) r : ℤ) - digits k (fun _ => 2^h) r =
      ∑ i ∈ range r, f i * 2^(k*i) := by
  induction r with
  | zero => simp [digits]
  | succ n ih =>
    have he : (bias h f n : ℤ) = f n + ↑((2:ℕ)^h) := by
      have := hf n
      rw [bias, show (2:ℤ)^h = ↑((2:ℕ)^h) by simp]
      omega
    rw [digits, digits, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
      sum_range_succ, ← ih]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, he]
    ring

private theorem exact_small {h r v : ℕ} {f : ℕ → ℤ}
    (hf : ∀ i, (f i).natAbs < 2^h)
    (hv : (v:ℤ) ≡ ∑ i ∈ range r, f i * 2^((h+1)*i) [ZMOD ↑((2:ℕ)^((h+1)*r))]) :
    (v + digits (h+1) (fun _ => 2^h) r) &&& (2^((h+1)*r)-1) =
      digits (h+1) (bias h f) r := by
  rw [← cast_digits f hf] at hv
  have hv' := hv.add_right (↑(digits (h+1) (fun _ => 2^h) r) : ℤ)
  rw [sub_add_cancel, ← Nat.cast_add, Int.natCast_modEq_iff] at hv'
  rw [Nat.and_two_pow_sub_one_eq_mod, hv', Nat.mod_eq_of_lt]
  exact digits_lt (bias_lt hf)

theorem compact_mod_general {a : List ℕ} {h r s t y : ℕ} {f : ℕ → ℤ}
    (hf : ∀ i, (f i).natAbs < 2^h)
    (hv : (↑(a.foldr (step (2^((h+1)*r)) (h+1) (t-s) (s-t)) 0) : ℤ) ≡
      ∑ i ∈ range r, f i * 2^((h+1)*i) [ZMOD ↑((2:ℕ)^((h+1)*r))])
    (hy : (y:ℤ) ≡ ∑ i ∈ range r, f i * 2^((h+1)*(r+1)*i)
      [ZMOD ↑((2:ℕ)^((h+1)*r*r))]) :
    compact a h r s t ≡ y [MOD 2^((h+1)*r*r)] := by
  have hbase : ∀ _ : ℕ, 2^h < (2:ℕ)^(h+1) := by
    intro _
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hsub := wide_digits_lt (h+1) r (f:=fun _ => 2^h) hbase
  dsimp only [compact]
  rw [exact_small hf hv, spread_digits _ _ _ _ (bias_lt hf), ← Int.natCast_modEq_iff,
    Nat.cast_sub (Nat.le_add_left_of_le hsub.le), Nat.cast_add]
  apply Int.ModEq.trans _ hy.symm
  rw [← cast_digits f hf]
  exact Int.add_modEq_right.sub_right _

end Erdos699.Seven.Jet.Dense

namespace Erdos699.Seven.Jet.Dense
open Finset

theorem cut_high_digits {n m k r : ℕ} (f : ℕ → ℤ)
    (hr : r ≤ n) (he : m ≤ k*r) :
    (∑ i ∈ range n, f i * (2:ℤ)^(k*i)) ≡
      ∑ i ∈ range r, f i * (2:ℤ)^(k*i) [ZMOD ↑((2:ℕ)^m)] := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [sum_range_add, Int.add_modEq_left_iff, Nat.cast_pow, Nat.cast_ofNat]
  apply dvd_sum
  intro i _
  apply dvd_mul_of_dvd_right
  exact pow_dvd_pow _ (he.trans (Nat.mul_le_mul_left k (Nat.le_add_right _ _)))

end Erdos699.Seven.Jet.Dense
