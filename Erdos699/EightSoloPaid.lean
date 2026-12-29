module

public import Erdos699.EightSoloBudget
public import Erdos699.Eight025CubicAbsurd
import all Erdos699.Eight025CubicForce

/-!
# The two-label row test with small divisors removed

Use the same interpolant as in the three-triple obstruction. The extra
label is chosen by size, so it pays both the two-label allowance and
the multiplier shared by the other two rows.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset ShortSpan Cubic025

set_option Elab.async false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 20000

variable {n j t u v w : ℕ} {A B C : Tri} {e f g : ℕ}

private theorem force_paid (hij : 8 < j) (hj : j ≤ n/2) (ho : ordering t u v w)
    (ha : Covers n j t A) (hb : Covers n j u B) (hef : e < f) (hf : f ≤ w)
    (hw : ∀ Z : ℕ, Nat.gcd (n-w) (j-e) ∣ Z → Nat.gcd (n-w) (j-f) ∣ Z →
      ∃ H : ℕ, 0 < H ∧ H ≤ 2^950 ∧ n-w ∣ H*Z)
    (hg : g ≤ v) (hd : 2^12000 < Nat.gcd (n-v) (j-g)) : F t u v w A B e f g n j = 0 := by
  let P := F t u v w A B e f g
  have hh : t < 8 ∧ u < 8 ∧ v < 8 ∧ w < 8 := by unfold ordering at ho; omega
  obtain ⟨hA,_,_,_,hpa⟩ := ha
  obtain ⟨hB,_,_,_,hpb⟩ := hb
  have hpay (r s : ℕ) (hr : r < 8) (hs : s ≤ r) (h : P r s = 0) :
      Nat.gcd (n-r) (j-s) ∣ (P n j).natAbs :=
    Cubic025.value_dvd (by omega) (by omega) h
  have h1 : n-t ∣ 420*(loss n j*(P n j).natAbs) := by
    unfold Tri.good at hA
    apply hpa
    · exact hpay t A.a (by omega) (by omega) (roots_t _ (by simp))
    · exact hpay t A.b (by omega) (by omega) (roots_t _ (by simp))
    exact hpay t A.c (by omega) (by omega) (roots_t _ (by simp))
  have h2 : n-u ∣ 420*(loss n j*(P n j).natAbs) := by
    unfold Tri.good at hB
    apply hpb
    · exact hpay u B.a (by omega) (by omega) (roots_u _ (by simp))
    · exact hpay u B.b (by omega) (by omega) (roots_u _ (by simp))
    exact hpay u B.c (by omega) (by omega) (roots_u _ (by simp))
  obtain ⟨H,hH,hlim,h3⟩ := hw _ (hpay w e (by omega) (by omega) root_e) (hpay w f (by omega) hf root_f)
  have h4 := hpay v g (by omega) hg root_g
  have hm : n-w ∣ 420*(H*(loss n j*(P n j).natAbs)) := by
    rw [Nat.mul_left_comm H]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h3 _) _
  exact Int.natAbs_eq_zero.mp (cubic_budget (by omega) ho hH hlim hd
    (Nat.gcd_dvd_left (n-v) (j-g)) h4 h1 h2 hm
    ((value_bound ho hA hB hef hf hg (by omega) le_rfl (by omega)).trans
      (Nat.mul_le_mul_right _ (by decide))))

private theorem grid_paid {n j t u v w : ℕ} {A B C : Tri} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ho : ordering t u v w)
    (ha : Covers n j t A) (hb : Covers n j u B) (hc : Rich n j v C)
    (hw : Conic025.Paid n j w) :
    ∃ e f g : ℕ, e < f ∧ f ≤ w ∧ g ≤ v ∧ F t u v w A B e f g n j = 0 ∧
      F t u v w A B e f g 0 0 = 0 ∧
      (∃ z : ℕ, z ≤ 1 ∧ F t u v w A B e f g 1 z = 0) ∧
      (∀ x ∈ ({C.a,C.b,C.c} : Finset ℕ), F t u v w A B e f g v x = 0) ∧
      (∀ x ∈ ({A.a,A.b,A.c} : Finset ℕ), 2^100 < Nat.gcd (n-t) (j-x)) := by
  have h8 : v < 8 ∧ v ∈ ({3,4,6,7} : Finset ℕ) := by
    unfold ordering at ho
    simp only [mem_insert,mem_singleton]
    omega
  obtain ⟨e,f,hef,hf,hpay⟩ := hw
  obtain ⟨g,hg,hd⟩ := big_label hij hj hbad hr h8.1
  obtain ⟨hC,hCa,hCb,hCc⟩ := hc
  unfold Tri.good at hC
  have hn := force_paid hij hj ho ha hb hef hf hpay hg hd
  have hroot (r s : ℕ) (hr : r < 8) (hs : s ≤ r) (h : 2^64 < Nat.gcd (n-r) (j-s)) :
      F t u v w A B e f g r s = 0 :=
    cubic_root hij hj ho ha.1 hb.1 hef hf hg hn hr hs h
  obtain ⟨z,hz,hz'⟩ := gcd_one hij hj hbad hr
  refine ⟨e,f,g,hef,hf,hg,hn,hroot 0 0 (by decide) (by decide) (gcd_zero hij hj hbad hr),
    ⟨z,hz,hroot 1 z (by decide) hz hz'⟩,?_,?_⟩
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    exact hroot v x h8.1 (by omega) (by rcases hx with rfl|rfl|rfl <;> omega)
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  obtain ⟨_,hAa,hAb,hAc,_⟩ := ha
  rcases hx with rfl|rfl|rfl <;> omega

theorem paid_absurd {n j t u v w : ℕ} {A B C : Tri} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ho : ordering t u v w)
    (ha : Covers n j t A) (hb : Covers n j u B) (hc : Rich n j v C)
    (hw : Conic025.Paid n j w) : False := by
  obtain ⟨e,f,g,hef,hf,hg,hn,h0,h1,hvc,hbig⟩ := grid_paid hij hj hbad hr ho ha hb hc hw
  exact impossible ho ha.1 hb.1 hc.1 hef hf hg hij hj hn h0 h1 hvc hbig

end Erdos699.Peaks.Eight.Solo
