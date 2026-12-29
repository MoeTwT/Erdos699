module

public import Erdos699.Eight025Quartic
public import Erdos699.Eight025QuarticForce
import Erdos699.Eight025CubicRoots
import Mathlib.Data.Int.ModEq

/-!
# From the four supported triples to a zero of a quartic

The interpolation also imposes a zero at the origin. Its common
divisor with the putative counterexample pays for all overlap factors.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Cubic025 ShortSpan Finset

set_option Elab.async false
set_option maxHeartbeats 1800000

variable {n j r s : ℕ} {A B C D : Tri} {a b c : ℤ}

theorem grid_dvd (hr : r ≤ n) (hs : s ≤ j) :
    ((Nat.gcd (n-r) (j-s) : ℕ) : ℤ) ∣
      F A B C D a b c n j - F A B C D a b c r s := by
  let g : ℤ := Nat.gcd (n-r) (j-s)
  have hx : (r : ℤ) ≡ n [ZMOD g] := by
    rw [Int.modEq_iff_dvd, ← Int.ofNat_sub hr]
    unfold g
    exact_mod_cast Nat.gcd_dvd_left (n-r) (j-s)
  have hy : (s : ℤ) ≡ j [ZMOD g] := by
    rw [Int.modEq_iff_dvd, ← Int.ofNat_sub hs]
    unfold g
    exact_mod_cast Nat.gcd_dvd_right (n-r) (j-s)
  have same (x : ℤ) : x ≡ x [ZMOD g] := Int.ModEq.refl _
  have hl (T : Tri) (i : ℤ) : L T a b c i s ≡ L T a b c i j [ZMOD g] :=
    ((((same _).mul (hy.add (same _))).add (same _)).add (same _)).mul
      (((hy.sub (same _)).mul (hy.sub (same _))).mul (hy.sub (same _)))
  have d (x : ℤ) := hx.sub (same x)
  have h1 := ((((d 4).neg.mul (d 6)).mul (d 7)).mul (hl A 3))
  have h2 := ((((same 2).mul (d 3)).mul (d 6)).mul (d 7)).mul (hl B 4)
  have h3 := ((((same 2).mul (d 3)).mul (d 4)).mul (d 7)).mul (hl C 6)
  have h4 := (((d 3).mul (d 4)).mul (d 6)).mul (hl D 7)
  have hR : R r ≡ R n [ZMOD g] := (((d 3).mul (d 4)).mul (d 6)).mul (d 7)
  exact Int.modEq_iff_dvd.mp (((same _).mul (((h1.add h2).sub h3).add h4)).sub
    ((same _).mul hR))

theorem vanish (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (ha : Supported n j 3 A) (hb : Supported n j 4 B)
    (hc : Supported n j 6 C) (hd : Supported n j 7 D)
    (hu : (F A B C D a b c n j).natAbs ≤ 2^80*n^4) : F A B C D a b c n j = 0 := by
  let P := F A B C D a b c
  have pay (t x : ℕ) (ht : t < 8) (hx : x ≤ t) (h : P t x = 0) :
      Nat.gcd (n-t) (j-x) ∣ (P n j).natAbs := by
    have hdiv := grid_dvd (A:=A) (B:=B) (C:=C) (D:=D) (a:=a) (b:=b) (c:=c)
      (by omega : t ≤ n) (by omega : x ≤ j)
    change ((Nat.gcd (n-t) (j-x) : ℕ) : ℤ) ∣ P n j - P t x at hdiv
    rw [h, sub_zero] at hdiv
    exact Int.natAbs_dvd_natAbs.mpr hdiv
  have row {t : ℕ} {T : Tri} (ht : t < 8) (hs : Supported n j t T)
      (h : ∀ x ∈ ({T.a,T.b,T.c} : Finset ℕ), P t x = 0) :
      n-t ∣ 420*(P n j).natAbs := by
    obtain ⟨⟨_,_,_⟩,_,_,_,hs'⟩ := hs
    exact hs' _ (pay t T.a ht (by omega) (h _ (by simp)))
      (pay t T.b ht (by omega) (h _ (by simp))) (pay t T.c ht (by omega) (h _ (by simp)))
  apply Int.natAbs_eq_zero.mp
  apply zero hij hj hbad hr _ hu
  · intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · apply row (by decide) ha
      intro x hx
      simp [P, F, raw, R, L, Tri.root x hx]
    · apply row (by decide) hb
      intro x hx
      simp [P, F, raw, R, L, Tri.root x hx]
    · apply row (by decide) hc
      intro x hx
      simp [P, F, raw, R, L, Tri.root x hx]
    apply row (by decide) hd
    intro x hx
    simp [P, F, raw, R, L, Tri.root x hx]
  exact pay 0 0 (by decide) (by decide) (by
    change F A B C D a b c 0 0 = 0
    rw [F, show R 0 = 504 by decide, mul_comm, sub_self])

end Erdos699.Peaks.Eight.Quartic025
