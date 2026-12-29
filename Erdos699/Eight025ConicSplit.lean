module

public import Erdos699.Eight025Conic
import Mathlib.Tactic.Ring

/-!
# Splitting a conic through pairs on four rows

The two initial rows give two possible matchings of their roots. The
coefficient of the square of X detects whether a matching factors the
conic. The finite check only uses labels in the four rows. The last
step works over all integers n and j, with no bound on their size.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Conic025

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private def split (t u v a b c d e : ℤ) : Prop :=
  (v-t)*(v-u)*(c-a)*(d-b)+(u-t)*H t u a b c d v e = 0

private instance (t u v a b c d e : ℤ) : Decidable (split t u v a b c d e) := by
  unfold split
  infer_instance

private def check (t u v w : ℕ) : Bool :=
  (List.range (t+1)).all fun b =>
  (List.range b).all fun a =>
  (List.range (u+1)).all fun d =>
  (List.range d).all fun c =>
  (List.range (v+1)).all fun e =>
    decide (F t u v a b c d e 0 0 ≠ 0) ||
    decide (split t u v a b c d e) ||
    decide (split t u v a b d c e) ||
    ((List.range (v+1)).all fun i => decide (i = e ∨ F t u v a b c d e v i ≠ 0)) ||
    ((List.range (w+1)).all fun f => decide (F t u v a b c d e w f ≠ 0))

private theorem check34 : check 3 4 6 7 = true := by decide +kernel
private theorem check36 : check 3 6 4 7 = true := by decide +kernel
private theorem check37 : check 3 7 4 6 = true := by decide +kernel
private theorem check46 : check 4 6 3 7 = true := by decide +kernel
private theorem check47 : check 4 7 3 6 = true := by decide +kernel
private theorem check67 : check 6 7 3 4 = true := by decide +kernel

private theorem checked {t u v w : ℕ} (h : ordering t u v w) :
    check t u v w = true := by
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact check34
  · exact check36
  · exact check37
  · exact check46
  · exact check47
  · exact check67

private def line (t u a c X Y : ℤ) : ℤ :=
  (X-t)*(Y-c) - (X-u)*(Y-a)

private theorem on_line {t u v a b c d e X Y : ℤ}
    (ht : v ≠ t) (hu : v ≠ u) (hs : split t u v a b c d e)
    (hf : F t u v a b c d e X Y = 0) :
    line t u a c X Y = 0 ∨ line t u b d X Y = 0 := by
  have he : (v-t)*(v-u) * (line t u a c X Y * line t u b d X Y) =
      (u-t)*F t u v a b c d e X Y +
      ((v-t)*(v-u)*(c-a)*(d-b)+(u-t)*H t u a b c d v e)*(X-t)*(X-u) := by
    unfold line F H
    ring
  unfold split at hs
  rw [hf,hs,mul_zero,zero_mul,zero_mul,zero_add] at he
  exact mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr ht) (sub_ne_zero.mpr hu)))

private theorem swap (t u v a b c d e X Y : ℤ) :
    F t u v a b d c e X Y = F t u v a b c d e X Y := by
  unfold F H
  ring

theorem no_split {t u v w a b c d e n j : ℕ}
    (hcase : ordering t u v w) (hab : a < b) (hb : b ≤ t) (hcd : c < d)
    (hd : d ≤ u) (he : e ≤ v) (hnj : F t u v a b c d e n j = 0)
    (h00 : F t u v a b c d e 0 0 = 0)
    (hev : ∃ i : ℕ, i ≤ v ∧ i ≠ e ∧ F t u v a b c d e v i = 0)
    (hfw : ∃ f g : ℕ, f < g ∧ g ≤ w ∧ F t u v a b c d e w f = 0 ∧
      F t u v a b c d e w g = 0)
    (hij : 8 < j) (hj : j ≤ n/2)
    (hne : ∀ x ∈ ({a,b} : Finset ℕ), ∀ y ∈ ({c,d} : Finset ℕ),
      (n-t)*(j-y) ≠ (n-u)*(j-x)) : False := by
  have hh := checked hcase
  have ht : (v : ℤ) ≠ t := by unfold ordering at hcase; omega
  have hu : (v : ℤ) ≠ u := by unfold ordering at hcase; omega
  have hsmall : t ≤ 7 ∧ u ≤ 7 := by unfold ordering at hcase; omega
  have off (x y : ℕ) (hx : x ∈ ({a,b} : Finset ℕ)) (hy : y ∈ ({c,d} : Finset ℕ)) :
      line t u x y n j ≠ 0 := by
    have h := hne x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    unfold line
    rw [sub_ne_zero]
    have ht' : t ≤ n := by omega
    have hu' : u ≤ n := by omega
    have hx' : x ≤ j := by omega
    have hy' : y ≤ j := by omega
    rw [← Int.ofNat_sub ht', ← Int.ofNat_sub hu', ← Int.ofNat_sub hx', ← Int.ofNat_sub hy',
      ← Nat.cast_mul, ← Nat.cast_mul]
    exact fun h0 => h (Int.ofNat_inj.mp h0)
  simp only [check, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hh
  have h := hh b (Nat.lt_succ_of_le hb) a hab d (Nat.lt_succ_of_le hd) c hcd e
    (Nat.lt_succ_of_le he)
  rcases h with (((h | h) | h) | h) | h
  · exact h h00
  · rcases on_line ht hu h hnj with h | h
    · exact off a c (by simp) (by simp) h
    · exact off b d (by simp) (by simp) h
  · have hf : F t u v a b d c e n j = 0 := (swap ..).trans hnj
    rcases on_line ht hu h hf with h | h
    · exact off a d (by simp) (by simp) h
    · exact off b c (by simp) (by simp) h
  · obtain ⟨i,hi,hne',hroot⟩ := hev
    exact ((h i (Nat.lt_succ_of_le hi)).resolve_left hne') hroot
  · obtain ⟨f,g,hfg,hg,hf,_⟩ := hfw
    exact h f (Nat.lt_succ_of_le (hfg.le.trans hg)) hf

end Erdos699.Peaks.Eight.Conic025
