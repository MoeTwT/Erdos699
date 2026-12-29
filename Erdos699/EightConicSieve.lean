module

public import Erdos699.Eight025ConicSplit
import all Erdos699.Eight025ConicSplit

/-!
# Conic sieve for all free row sets

Every row, including rows zero and one, must have a large prime. A nonzero
value dividing 210^20 has none. The finite certificate uses the two choices
of matching at the first pair of rows and distinct roots at the other rows.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Conic025

set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 40000

def smooth (x : ℤ) : Prop := x.natAbs ∣ 210^20

instance (x : ℤ) : Decidable (smooth x) := by unfold smooth; infer_instance

private def allCheck (t u v w : ℕ) : Bool :=
  (List.range (t+1)).all fun b =>
  (List.range b).all fun a =>
  (List.range (u+1)).all fun d =>
  (List.range d).all fun c =>
  (List.range (v+1)).all fun e =>
    decide (smooth (F t u v a b c d e 0 0)) ||
    decide (smooth (F t u v a b c d e 1 0) ∧ smooth (F t u v a b c d e 1 1)) ||
    decide (split t u v a b c d e) ||
    decide (split t u v a b d c e) ||
    ((List.range (v+1)).all fun i => decide (i = e ∨ F t u v a b c d e v i ≠ 0)) ||
    ((List.range (w+1)).all fun g => decide (F t u v a b c d e w g ≠ 0) ||
      (List.range g).all fun f => decide (F t u v a b c d e w f ≠ 0))

def orders : List (ℕ × ℕ × ℕ × ℕ) :=
  [(2,5,6,7),(2,6,5,7),(2,7,5,6),(5,6,2,7),(5,7,2,6),(6,7,2,5),
   (3,4,5,7),(3,5,4,7),(3,7,4,5),(4,5,3,7),(4,7,3,5),(5,7,3,4),
   (3,4,6,7),(3,6,4,7),(3,7,4,6),(4,6,3,7),(4,7,3,6),(6,7,3,4),
   (3,5,6,7),(3,6,5,7),(3,7,5,6),(5,6,3,7),(5,7,3,6),(6,7,3,5),
   (4,5,6,7),(4,6,5,7),(4,7,5,6),(5,6,4,7),(5,7,4,6),(6,7,4,5)]

private theorem selected2567 : allCheck 2 5 6 7 = true := by decide +kernel
private theorem selected2657 : allCheck 2 6 5 7 = true := by decide +kernel
private theorem selected2756 : allCheck 2 7 5 6 = true := by decide +kernel
private theorem selected5627 : allCheck 5 6 2 7 = true := by decide +kernel
private theorem selected5726 : allCheck 5 7 2 6 = true := by decide +kernel
private theorem selected6725 : allCheck 6 7 2 5 = true := by decide +kernel
private theorem selected3457 : allCheck 3 4 5 7 = true := by decide +kernel
private theorem selected3547 : allCheck 3 5 4 7 = true := by decide +kernel
private theorem selected3745 : allCheck 3 7 4 5 = true := by decide +kernel
private theorem selected4537 : allCheck 4 5 3 7 = true := by decide +kernel
private theorem selected4735 : allCheck 4 7 3 5 = true := by decide +kernel
private theorem selected5734 : allCheck 5 7 3 4 = true := by decide +kernel
private theorem selected3467 : allCheck 3 4 6 7 = true := by decide +kernel
private theorem selected3647 : allCheck 3 6 4 7 = true := by decide +kernel
private theorem selected3746 : allCheck 3 7 4 6 = true := by decide +kernel
private theorem selected4637 : allCheck 4 6 3 7 = true := by decide +kernel
private theorem selected4736 : allCheck 4 7 3 6 = true := by decide +kernel
private theorem selected6734 : allCheck 6 7 3 4 = true := by decide +kernel
private theorem selected3567 : allCheck 3 5 6 7 = true := by decide +kernel
private theorem selected3657 : allCheck 3 6 5 7 = true := by decide +kernel
private theorem selected3756 : allCheck 3 7 5 6 = true := by decide +kernel
private theorem selected5637 : allCheck 5 6 3 7 = true := by decide +kernel
private theorem selected5736 : allCheck 5 7 3 6 = true := by decide +kernel
private theorem selected6735 : allCheck 6 7 3 5 = true := by decide +kernel
private theorem selected4567 : allCheck 4 5 6 7 = true := by decide +kernel
private theorem selected4657 : allCheck 4 6 5 7 = true := by decide +kernel
private theorem selected4756 : allCheck 4 7 5 6 = true := by decide +kernel
private theorem selected5647 : allCheck 5 6 4 7 = true := by decide +kernel
private theorem selected5746 : allCheck 5 7 4 6 = true := by decide +kernel
private theorem selected6745 : allCheck 6 7 4 5 = true := by decide +kernel

private theorem all_checked : ∀ q ∈ orders, allCheck q.1 q.2.1 q.2.2.1 q.2.2.2 = true := by
  intro q hq
  simp only [orders,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact selected2567
  · exact selected2657
  · exact selected2756
  · exact selected5627
  · exact selected5726
  · exact selected6725
  · exact selected3457
  · exact selected3547
  · exact selected3745
  · exact selected4537
  · exact selected4735
  · exact selected5734
  · exact selected3467
  · exact selected3647
  · exact selected3746
  · exact selected4637
  · exact selected4736
  · exact selected6734
  · exact selected3567
  · exact selected3657
  · exact selected3756
  · exact selected5637
  · exact selected5736
  · exact selected6735
  · exact selected4567
  · exact selected4657
  · exact selected4756
  · exact selected5647
  · exact selected5746
  · exact selected6745

theorem sieve {t u v w a b c d e n j : ℕ}
    (hcase : (t,u,v,w) ∈ orders) (hvt : v ≠ t) (hvu : v ≠ u)
    (ht7 : t ≤ 7) (hu7 : u ≤ 7) (hab : a < b) (hb : b ≤ t) (hcd : c < d)
    (hd : d ≤ u) (he : e ≤ v) (hnj : F t u v a b c d e n j = 0)
    (h00 : ¬ smooth (F t u v a b c d e 0 0))
    (h1 : ¬ (smooth (F t u v a b c d e 1 0) ∧ smooth (F t u v a b c d e 1 1)))
    (hev : ∃ i : ℕ, i ≤ v ∧ i ≠ e ∧ F t u v a b c d e v i = 0)
    (hfw : ∃ f g : ℕ, f < g ∧ g ≤ w ∧ F t u v a b c d e w f = 0 ∧
      F t u v a b c d e w g = 0)
    (hij : 8 < j) (hj : j ≤ n/2)
    (hne : ∀ x ∈ ({a,b} : Finset ℕ), ∀ y ∈ ({c,d} : Finset ℕ),
      (n-t)*(j-y) ≠ (n-u)*(j-x)) : False := by
  have hh : allCheck t u v w = true := all_checked _ hcase
  have ht : (v : ℤ) ≠ t := by omega
  have hu : (v : ℤ) ≠ u := by omega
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
  simp only [allCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hh
  have h := hh b (Nat.lt_succ_of_le hb) a hab d (Nat.lt_succ_of_le hd) c hcd e
    (Nat.lt_succ_of_le he)
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact h00 h
  · exact h1 h
  · rcases on_line ht hu h hnj with h | h
    · exact off a c (by simp) (by simp) h
    · exact off b d (by simp) (by simp) h
  · have hf : F t u v a b d c e n j = 0 := (swap ..).trans hnj
    rcases on_line ht hu h hf with h | h
    · exact off a d (by simp) (by simp) h
    · exact off b c (by simp) (by simp) h
  · obtain ⟨i,hi,hne',hroot⟩ := hev
    exact ((h i (Nat.lt_succ_of_le hi)).resolve_left hne') hroot
  · obtain ⟨f,g,hfg,hg,hf,hg0⟩ := hfw
    exact ((h g (Nat.lt_succ_of_le hg)).resolve_left (not_not.mpr hg0)) f hfg hf

end Erdos699.Peaks.Eight.Conic025
