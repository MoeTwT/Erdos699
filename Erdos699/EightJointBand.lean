module

public import Erdos699.EightJointColumns
public import Erdos699.EightJointProjection

/-!
# Five consecutive values of a projected digit

An axis has the same full-power congruence as the original columns.
On the sum axis the only excluded value is x+y=n.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm
open Finset Slots PairMass SplitSieve

set_option Elab.async false
set_option maxHeartbeats 1600000

variable {n j x y p q : ℕ}

theorem cast_dvd {z : ℕ} (hd : q ∣ z - z%p) : (q:ℤ) ∣ (z:ℤ) - (z%p:ℕ) := by
  rw [← Nat.cast_sub (Nat.mod_le _ _)]
  exact Int.natCast_dvd_natCast.mpr hd

theorem axis_dvd (A : Axis) (hn : q ∣ n - n%p) (hx : q ∣ x - x%p) (hy : q ∣ y - y%p) :
    (q:ℤ) ∣ A.eval n x y - A.eval (n%p:ℕ) (x%p:ℕ) (y%p:ℕ) := by
  cases A with
  | row => exact cast_dvd hn
  | column => exact cast_dvd hy
  | sum =>
    unfold Axis.eval
    convert dvd_sub (dvd_add (cast_dvd hx) (cast_dvd hy)) (cast_dvd hn) using 1
    ring

theorem axis_size (h : Fails n j) (hx : Allowed n x) (hy : Allowed n y) (hy' : 8 ≤ y)
    (hne : x+y ≠ n) (A : Axis) :
    7 < (A.eval n x y).natAbs ∧ (A.eval n x y).natAbs ≤ n := by
  have hx' := hx.1
  have hy'' := hy.1
  cases A with
  | row => simp only [Axis.eval]; omega
  | column => simp only [Axis.eval]; omega
  | sum =>
    obtain ⟨p,_,h8,hn,hp⟩ := common h
    have hd : (p:ℤ) ∣ (x:ℤ)+y-n :=
      dvd_sub (dvd_add (Int.natCast_dvd_natCast.mpr (hp x hx))
        (Int.natCast_dvd_natCast.mpr (hp y hy))) (Int.natCast_dvd_natCast.mpr hn)
    have hd' : p ∣ ((x:ℤ)+y-n).natAbs := Int.natAbs_dvd_natAbs.mpr hd
    have := Nat.le_of_dvd (by omega) hd'
    simp only [Axis.eval]
    omega

def start (l : ℤ) := min 3 (max (-7) l)

def bandProduct (z l : ℤ) : ℕ :=
  ∏ i ∈ range 5, (z-(start l+(i:ℤ))).natAbs

theorem band_size {z : ℤ} (h : 7 < z.natAbs ∧ z.natAbs ≤ n) (l : ℤ) :
    0 < bandProduct z l ∧ bandProduct z l ≤ (16*n)^5 := by
  unfold bandProduct
  constructor
  · refine prod_pos fun i hi => ?_
    have := mem_range.mp hi
    unfold start
    omega
  · refine (prod_le_pow_card _ _ (16*n) ?_).trans_eq (by rw [card_range])
    intro i hi
    have := mem_range.mp hi
    unfold start
    omega

theorem band_dvd {z l u : ℤ} (hu : -7 ≤ u ∧ u ≤ 7) (hl : l ≤ u ∧ u ≤ l+4)
    (hd : (q:ℤ) ∣ z-u) : q ∣ bandProduct z l := by
  have hi : (u-start l).toNat ∈ range 5 := mem_range.mpr (by unfold start; omega)
  unfold bandProduct
  apply dvd_trans _ (dvd_prod_of_mem _ hi)
  rw [show start l + ((u-start l).toNat:ℤ) = u by unfold start; omega]
  exact Int.natAbs_dvd_natAbs.mpr hd

theorem all_dvd {m : ℕ} (h : ∀ p ∈ primes n, top n 8 p ∣ m) :
    (∏ p ∈ primes n, top n 8 p) ∣ m := by
  suffices ∀ S : Finset ℕ, S ⊆ primes n → (∏ p ∈ S, top n 8 p) ∣ m from
    this _ (Subset.refl _)
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    intro hs
    have hp' := hs (mem_insert_self p S)
    have hs' := (subset_insert p S).trans hs
    have hc : (top n 8 p).Coprime (∏ q ∈ S, top n 8 q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact Nat.coprime_pow_primes _ _ (PairMass.mem hp').1 (PairMass.mem (hs' hq)).1
        (by rintro rfl; contradiction)
    rw [prod_insert hp]
    exact hc.mul_dvd_of_dvd_of_dvd (h p hp') (ih hs')

end Erdos699.Peaks.Eight.JointForm
