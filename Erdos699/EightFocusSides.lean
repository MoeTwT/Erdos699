module

public import Erdos699.EightFocusDefs

/-! # The two column products pay the orders removed from the polynomial -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Focus
open Finset Slots Residual
set_option Elab.async false
set_option maxHeartbeats 1900000

def sides (n j : ℕ) := block j axis * block (n-j) axis

theorem sides_pos {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2) : 0 < sides n j :=
  Nat.mul_pos (block_pos hij.le axis) (block_pos (by omega) axis)

theorem sides_le {n j : ℕ} (hj : j ≤ n/2) : sides n j ≤ n^24 := by
  have h : ∑ i ∈ range 8, axis i = 12 := by decide +kernel
  rw [show 24 = 12+12 by decide, pow_add]
  exact Nat.mul_le_mul (block_upper (by omega : j ≤ n) h) (block_upper (Nat.sub_le n j) h)

theorem sides_dvd {n j t s q : ℕ} (hij : 8 < j) (hj : j ≤ n/2) (ht : t < 8) (hs : s ≤ t)
    (hx : q ∣ n-t) (hy : q ∣ j-s) :
    q^(axis s + axis (t-s)) ∣ sides n j := by
  have hz : q ∣ n-j-(t-s) := by
    rw [show n-j-(t-s) = n-t-(j-s) by omega]
    exact Nat.dvd_sub hx hy
  rw [pow_add]
  apply Nat.mul_dvd_mul
  · exact (pow_dvd_pow_of_dvd hy _).trans
      (dvd_prod_of_mem (fun a => (j-a)^axis a) (mem_range.mpr (by omega : s < 8)))
  exact (pow_dvd_pow_of_dvd hz _).trans
    (dvd_prod_of_mem (fun a => (n-j-a)^axis a) (mem_range.mpr (by omega : t-s < 8)))

theorem paste {n j p t s F : ℕ} (hij : 8 < j) (hj : j ≤ n/2) (ht : t < 8) (hs : s ≤ t)
    (hx : top n 8 p ∣ n-t) (hy : top n 8 p ∣ j-s)
    (hd : top n 8 p ^ jet t s ∣ F) :
    top n 8 p ^ weight t ∣ F * sides n j := by
  have h : weight t ≤ jet t s + (axis s + axis (t-s)) := by unfold jet; omega
  apply dvd_trans (pow_dvd_pow (top n 8 p) h)
  rw [pow_add]
  exact Nat.mul_dvd_mul hd (sides_dvd hij hj ht hs hx hy)

end Erdos699.Peaks.Eight.Quint.Pencil.Focus
