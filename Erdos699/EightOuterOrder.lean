module

public import Erdos699.EightOuterDefs

/-! # Prime orders for the twelve outer cells

The two products of degree 29 supply the column orders subtracted
from each row weight. The polynomial and the loss on the outer cells
together supply the remaining order.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Outer
open Finset Slots Residual
set_option Elab.async false
set_option maxHeartbeats 2200000

def sides (n j : ℕ) := block j axis * block (n-j) axis

theorem sides_pos {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2) : 0 < sides n j :=
  Nat.mul_pos (block_pos hij.le axis) (block_pos (by omega) axis)

theorem sides_le {n j : ℕ} (hj : j ≤ n/2) : sides n j ≤ n^58 := by
  have h : ∑ i ∈ range 8, axis i = 29 := by decide +kernel
  rw [show 58 = 29+29 by decide, pow_add]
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

theorem order_bound {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {G : Biv} {V : Field} (hG : Focus.fits G V jet cost)
    (hf : 0 < valAt G n j * Focus.loss n j V cost * sides n j)
    (p t : ℕ) (hp : p.Prime) (hp8 : 8 ≤ p) (ht : t < 8) (hd : top n 8 p ∣ n-t) :
    weight t * depth n 8 p ≤
      (valAt G n j * Focus.loss n j V cost * sides n j).factorization p := by
  rcases Nat.eq_zero_or_pos (depth n 8 p) with he|he
  · simp only [he,Nat.mul_zero,Nat.zero_le]
  have h8 : 8 < p := lt_of_le_of_ne hp8 (by rintro rfl; exact (by decide : ¬Nat.Prime 8) hp)
  obtain ⟨ht',hs,hc⟩ := LiftDigit.label_of_top hij hj hbad hp h8 ht hd he
  let s := j % top n 8 p
  have hmem : p ∈ cellSet n j t s :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp,hc,Nat.choose_ne_zero (by omega)⟩,h8⟩,ht'⟩,rfl⟩
  have hlocal := Focus.local_dvd hG (cost_le t s) ht hs (by omega) (Nat.mod_le j _) hmem
  apply (hp.pow_dvd_iff_le_factorization hf.ne').mp
  rw [Nat.mul_comm,pow_mul]
  exact paste hij hj ht hs hd (Nat.dvd_sub_mod j) hlocal

end Erdos699.Peaks.Eight.Quint.Pencil.Outer
