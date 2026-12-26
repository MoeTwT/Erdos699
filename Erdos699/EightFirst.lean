module

public import Erdos699.EightForcing
public import Erdos699.EightPoly40
public import Erdos699.Rational
public import Erdos699.RowSlope

/-!
# The first two positions cannot be empty

At zero we reduce the denominator of j/n. At one we use a degree-40
polynomial with multiplicity 29 at each of the two points in this row.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Finset

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 2500000

private theorem denom {n j : ℕ} (hlarge : 2^1024 ≤ n) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hd : n ∣ 420*j) : False := by
  let g := j.gcd n
  let a := j/g
  let q := n/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega : 0 < j)
  have ha : a*g = j := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hq : q*g = n := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have ha0 : 0 < a := Nat.pos_of_mul_pos_right (by rw [ha]; omega : 0 < a*g)
  have haq : a < q := Nat.lt_of_mul_lt_mul_right (by rw [ha,hq];omega : a*g < q*g)
  have hc : a.Coprime q := Nat.coprime_div_gcd_div_gcd hg
  have h420 : q ∣ 420 := by
    apply hc.symm.dvd_of_dvd_mul_right
    apply (Nat.mul_dvd_mul_iff_right hg).mp
    rw [hq, mul_assoc, ha]
    exact hd
  have he : q*j = a*n := by rw [← ha, ← hq, mul_left_comm]
  apply hbad (rational_strip (D:=0) (by decide : 1 ≤ 8) hij hj (by omega : 2 ≤ q)
    haq.le hc (by rw [he]; simp) ?_)
  have hu := Nat.le_of_dvd (by decide : 0 < 420) h420
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (show 0+q*34 ≤ 0+420*34 by omega) 22)) _).trans (le_trans (by decide +kernel) hlarge)

theorem zero_occupied {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p) :
    ∃ p ∈ indices 8, pos p = 0 := by
  by_contra! h
  have hallow : Row.allowed (n-0) 8 420 := by
    intro p k hp hpk hh
    by_cases hk : k = 0
    · simp [hk]
    have hm : p ∈ indices 8 := by
      have hp8 : p ≠ 8 := by rintro rfl;exact (by decide : ¬Nat.Prime 8) hp
      have hl := Nat.le_self_pow hk p
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
    have hk' : k ≤ depth n 8 p :=
      ((hp.pow_dvd_iff_le_factorization (by omega : n-0 ≠ 0)).mp hpk).trans
        (le_sup (f:=fun a => (n-a).factorization p) (mem_range.mpr (by decide : 0 < 8)))
    have hp' := (pow_dvd_pow p hk').trans (hd p)
    rw [Nat.sub_zero] at hpk
    have hl := ht p
    have hv := h p hm
    have hu : p^k ∣ pos p := by
      simpa only [Nat.sub_sub_self (by omega : pos p ≤ n)] using Nat.dvd_sub hpk hp'
    have hh' := Nat.le_of_dvd (by omega : 0 < pos p) hu
    have : ∀ v : Fin 8, 0 < v.val → v.val ∣ 420 := by decide +kernel
    exact this ⟨p^k,by omega⟩ (pow_pos hp.pos _)
  have hl : 2^8192 ≤ n := le_of_not_gt (fun h => hbad (eight_initial_8192 hij hj h))
  apply denom (le_trans (by decide +kernel) hl) hij hj hbad
  simpa [Nat.dist_eq_max_sub_min] using
    Row.support (a:=0) (q:=1) (t:=0) hij hj hbad (by decide) hallow (by decide)

theorem numerical {n j D M B C E F : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos m : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hF : 0 < F) (hb : F ≤ 2^B * n^D) (hv : Covers j (n-j) F m)
    (hm : ∑ s ∈ range 8, m s = M) (he : E+D=M) (hc : 840^M * 2^B ≤ 2^C) :
    E*1000000 ≤ ((Nine.Quad.pack pos).map m).dot (Nine.levels n) +
      ((Nine.Quad.pack pos).map m).sum + C/100 := by
  apply Nine.weight_lower (pos:=pos) (m:=m) (large hij hj hbad) (by omega)
  have hp := prime_bound hij hj hbad hF hv 11 (pos 11) (by decide) (by decide) (ht 11) (hd 11)
  have h := weighted (b:=11) hij hj ht hd hbad hp hm he hF hb hv
  rw [show (indices 8).filter (· ≠ 11) = indices 9 by decide +kernel] at h
  apply h.trans (Nat.mul_le_mul hc ?_)
  apply prod_le_prod
  intro p hmem
  apply Nat.pow_le_pow_left
  apply Nat.pow_le_pow_right (mem_filter.mp hmem).2.pos
  exact Finset.sup_le (fun s hs =>
    le_sup (f := fun t => (n-t).factorization p) (range_mono (by decide : 8 ≤ 9) hs))

theorem one_occupied {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p) :
    ∃ p ∈ indices 8, pos p = 1 := by
  by_contra! h
  obtain ⟨F,hF,hb,hv⟩ := P40.witness hij hj
  have hc := numerical (M:=90) (E:=28) (C:=1708) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have hall : ∀ t : Fin 8, t.val ≠ 1 → P40.m t ≤ 9 := by decide +kernel
  have hu (p : ℕ) (hp : p ∈ indices 8) : P40.m (pos p) ≤ 9 :=
    hall ⟨pos p,ht p⟩ (h p hp)
  let w := (Nine.Quad.pack pos).map P40.m
  have hw : w.LE ⟨9,9,9,9⟩ :=
    ⟨hu 2 (by decide), hu 3 (by decide), hu 5 (by decide), hu 7 (by decide)⟩
  have ht' := Nine.Envelope.total_le (large hij hj hbad) (by omega)
  have hle : w.dot (Nine.levels n) ≤ 9 * (Nine.levels n).sum := by
    unfold Nine.Quad.dot Nine.Quad.sum
    obtain ⟨ha,hb,hc,hd⟩ := hw
    simp only [Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ ha)
      (Nat.mul_le_mul_right _ hb)) (Nat.mul_le_mul_right _ hc)) (Nat.mul_le_mul_right _ hd)
  have hw' : w.sum ≤ 36 := by
    obtain ⟨ha,hb,hc,hd⟩ := hw
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hb) hc) hd
  change 28*1000000 ≤ w.dot (Nine.levels n) + w.sum + 1708/100 at hc
  omega

end Erdos699.Peaks.Eight
