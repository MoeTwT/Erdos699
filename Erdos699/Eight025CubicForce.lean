module

public import Erdos699.Eight025ConicForce
public import Erdos699.Eight025CubicRows
public import Erdos699.Eight025CubicValue
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Tactic.Ring

/-!
# Three complete rows and one further large label force a cubic equation
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Cubic025
open Finset

set_option Elab.async false
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 5000

variable {n j t u v w : ℕ} {A B C : Tri} {e f g : ℕ}

theorem four_rows {d M : ℕ} (hn : 8 ≤ n)
    (ho : t < 8 ∧ u < 8 ∧ v < 8 ∧ w < 8 ∧ t ≠ u ∧ t ≠ v ∧ t ≠ w ∧
      u ≠ v ∧ u ≠ w ∧ v ≠ w)
    (hg : d ∣ n-v) (ha : n-t ∣ M) (hb : n-u ∣ M) (hc : n-w ∣ M) (hd : d ∣ M) :
    d*((n-w)*((n-t)*(n-u))) ∣ 420^6*M := by
  have ht : t < 8 := by omega
  have hu : u < 8 := by omega
  have hv : v < 8 := by omega
  have hw : w < 8 := by omega
  have h3 := Conic025.three_rows hn ht hu hw (by omega) (by omega) (by omega)
    (dvd_refl _) ha hb hc
  have h1 := Conic025.overlap hn hv ht (by omega) hg (dvd_refl _)
  have h2 := Conic025.overlap hn hv hu (by omega) hg (dvd_refl _)
  have h4 := Conic025.overlap hn hv hw (by omega) hg (dvd_refl _)
  have h5 : Nat.gcd d ((n-t)*(n-u)) ∣ 420*420 :=
    (gcd_mul_dvd_mul_gcd d (n-t) (n-u)).trans (Nat.mul_dvd_mul h1 h2)
  rw [show 420^6*M = (420*(420*420))*(420^3*M) by ring]
  exact Conic025.combine (dvd_mul_of_dvd_right hd _) h3
    ((gcd_mul_dvd_mul_gcd d (n-w) ((n-t)*(n-u))).trans (Nat.mul_dvd_mul h4 h5))

private theorem force_bound {d Z H : ℕ} (hn : 16 ≤ n) (ho : t < 8 ∧ u < 8 ∧ w < 8)
    (hg : 2^150*H < d) (hp : 0 < H) (hd : d*((n-w)*((n-t)*(n-u))) ∣ 420^6*(420*(H*Z)))
    (hb : Z ≤ 2^60*n^3) : Z = 0 := by
  by_contra! hne
  have h1 := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 420^6)
    (Nat.mul_pos (by decide) (Nat.mul_pos hp (Nat.pos_of_ne_zero hne)))) hd
  have h2 : n^3 ≤ 8*((n-w)*((n-t)*(n-u))) := by
    rw [show n^3 = n*(n*n) by ring,
      show 8*((n-w)*((n-t)*(n-u))) = 2*(n-w)*(2*(n-t)*(2*(n-u))) by ring]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have h3 : d * n^3 ≤ (8*420^6*420*2^60*H)*n^3 := by
    calc
      _ ≤ d*(8*((n-w)*((n-t)*(n-u)))) := Nat.mul_le_mul_left _ h2
      _ = 8*(d*((n-w)*((n-t)*(n-u)))) := by ring
      _ ≤ 8*(420^6*(420*(H*Z))) := Nat.mul_le_mul_left _ h1
      _ ≤ 8*(420^6*(420*(H*(2^60*n^3)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)))
      _ = _ := by rw [Nat.mul_left_comm H]; simp only [Nat.mul_assoc]
  exact hg.not_ge ((Nat.le_of_mul_le_mul_right h3 (pow_pos (by omega : 0 < n) _)).trans (Nat.mul_le_mul_right H (by decide)))

theorem cubic_zero {Z : ℕ} (hij : 8 < j) (hj : j ≤ n/2) (ho : ordering t u v w)
    (h0 : 2^150 < Nat.gcd n j) (h1 : n-t ∣ 420*Z) (h2 : n-u ∣ 420*Z)
    (h3 : n-v ∣ 420*Z) (hg : Nat.gcd n j ∣ Z) (hb : Z ≤ 2^60*n^3) : Z = 0 := by
  unfold ordering at ho
  have hd := four_rows (v:=0) (by omega : 8 ≤ n) (by omega)
    (Nat.gcd_dvd_left n j) h1 h2 h3 (dvd_mul_of_dvd_right hg _)
  exact force_bound (H:=1) (t:=t) (u:=u) (w:=v) (by omega) (by omega) (by simpa using h0) (by decide) (by simpa using hd) hb

private theorem value_dvd {r s : ℕ} (hr : r ≤ n) (hs : s ≤ j)
    (h0 : F t u v w A B e f g r s = 0) :
    Nat.gcd (n-r) (j-s) ∣ (F t u v w A B e f g n j).natAbs := by
  have h := grid_dvd (t:=t) (u:=u) (v:=v) (w:=w) (A:=A) (B:=B) (e:=e) (f:=f) (g:=g) hr hs
  rw [h0,sub_zero] at h
  exact Int.natAbs_dvd_natAbs.mpr h

theorem cubic_force_paid (hij : 8 < j) (hj : j ≤ n/2) (ho : ordering t u v w)
    (ha : Supported n j t A) (hb : Supported n j u B) (hef : e < f) (hf : f ≤ w)
    (hw : ∀ Z : ℕ, Nat.gcd (n-w) (j-e) ∣ Z → Nat.gcd (n-w) (j-f) ∣ Z →
      ∃ H : ℕ, 0 < H ∧ H ≤ 2^950 ∧ n-w ∣ H*Z)
    (hg : g ≤ v) (hd : 2^2000 < Nat.gcd (n-v) (j-g)) : F t u v w A B e f g n j = 0 := by
  let P := F t u v w A B e f g
  have hh : t < 8 ∧ u < 8 ∧ v < 8 ∧ w < 8 := by unfold ordering at ho; omega
  obtain ⟨hA,_,_,_,hpa⟩ := ha
  obtain ⟨hB,_,_,_,hpb⟩ := hb
  have hpay (r s : ℕ) (hr : r < 8) (hs : s ≤ r) (h : P r s = 0) :
      Nat.gcd (n-r) (j-s) ∣ (P n j).natAbs :=
    value_dvd (by omega) (by omega) h
  have h1 : n-t ∣ 420*(P n j).natAbs := by
    unfold Tri.good at hA
    apply hpa
    · exact hpay t A.a (by omega) (by omega) (roots_t _ (by simp))
    · exact hpay t A.b (by omega) (by omega) (roots_t _ (by simp))
    exact hpay t A.c (by omega) (by omega) (roots_t _ (by simp))
  have h2 : n-u ∣ 420*(P n j).natAbs := by
    unfold Tri.good at hB
    apply hpb
    · exact hpay u B.a (by omega) (by omega) (roots_u _ (by simp))
    · exact hpay u B.b (by omega) (by omega) (roots_u _ (by simp))
    exact hpay u B.c (by omega) (by omega) (roots_u _ (by simp))
  obtain ⟨H,hH,hlim,h3⟩ := hw _ (hpay w e (by omega) (by omega) root_e) (hpay w f (by omega) hf root_f)
  have h4 := hpay v g (by omega) hg root_g
  have hdiv : Nat.gcd (n-v) (j-g)*((n-w)*((n-t)*(n-u))) ∣ 420^6*(420*(H*(P n j).natAbs)) := by
    apply four_rows (by omega) (by unfold ordering at ho; omega) (Nat.gcd_dvd_left (n-v) (j-g))
    · rw [Nat.mul_left_comm 420]
      exact dvd_mul_of_dvd_right h1 _
    · rw [Nat.mul_left_comm 420]
      exact dvd_mul_of_dvd_right h2 _
    · exact dvd_mul_of_dvd_right h3 _
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h4 _) _
  have hd' : 2^150*H < Nat.gcd (n-v) (j-g) :=
    ((Nat.mul_le_mul_left _ hlim).trans (by decide : 2^150*2^950 ≤ 2^2000)).trans_lt hd
  exact Int.natAbs_eq_zero.mp (force_bound (by omega) (by omega) hd' hH hdiv
    ((value_bound ho hA hB hef hf hg (by omega) le_rfl (by omega)).trans
      (Nat.mul_le_mul_right _ (by decide))))

theorem cubic_root {r s : ℕ} (hij : 8 < j) (hj : j ≤ n/2) (ho : ordering t u v w)
    (ha : A.good t) (hb : B.good u) (hef : e < f) (hf : f ≤ w) (hg : g ≤ v)
    (h0 : F t u v w A B e f g n j = 0) (hr : r < 8) (hs : s ≤ r)
    (hbig : 2^64 < Nat.gcd (n-r) (j-s)) : F t u v w A B e f g r s = 0 := by
  apply Conic025.root_of_large h0 (grid_dvd (by omega : r ≤ n) (by omega : s ≤ j))
  exact (value_bound ho ha hb hef hf hg le_rfl (by omega) (by omega)).trans_lt
    (lt_trans (by decide : 2^50*7^3 < 2^64) hbig)

end Erdos699.Peaks.Eight.Cubic025
