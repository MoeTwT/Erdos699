module

public import Erdos699.EightJointBand
public import Erdos699.EightLineCoverLoss

/-!
# Escaping a congruence after discarding a small prime-power product

Normalize the slope by reflection. The label c*t-r lies in [0,7c],
so at most five integers in a single residue class are possible.
For c above seven the label determines t by ceiling division. Use the
row itself in this case to keep the bound independent of the modulus.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm
open Finset Slots PairMass SplitSieve

set_option Elab.async false
set_option maxHeartbeats 1600000

private def projectionValue (n x c : ℕ) := if c ≤ 7 then c*n-x else n

private def projectLabel (c z : ℕ) :=
  if c ≤ 7 then min (7*c) z else min 7 ((z+7)/c)

private theorem bounds {n x c : ℕ} (h : x+8 ≤ n) (hc : 1 ≤ c) (z : ℕ) :
    0 < projectionValue n x c - projectLabel c z ∧
      projectionValue n x c - projectLabel c z ≤ 16*n := by
  unfold projectionValue projectLabel
  split
  next he =>
    have h1 := Nat.mul_le_mul_left c h
    have h2 := Nat.mul_le_mul_right x hc
    have h3 := Nat.mul_le_mul_right n he
    rw [Nat.mul_add, Nat.mul_comm c 8] at h1
    omega
  next =>
    exact ⟨Nat.sub_pos_of_lt ((min_le_left _ _).trans_lt (by omega)),
      (Nat.sub_le n _).trans (by omega)⟩

private theorem proj_dvd {n x c p q : ℕ} (hx : x+8 ≤ n) (hc : 1 ≤ c)
    (ht : n%p < 8) (hr : x%p ≤ n%p) (hn : q ∣ n-n%p) (hxq : q ∣ x-x%p) :
    q ∣ projectionValue n x c - projectLabel c (c*(n%p)-x%p) := by
  have hrt : x%p ≤ c*(n%p) := hr.trans (Nat.le_mul_of_pos_left _ hc)
  unfold projectionValue projectLabel
  split
  next =>
    have h1 := Nat.mul_le_mul_left c (show n%p ≤ 7 by omega)
    rw [Nat.mul_comm c 7] at h1
    have h2 := hx.trans (Nat.le_mul_of_pos_left n hc)
    have h3 := Nat.mod_le x p
    have h4 := Nat.mul_le_mul_left c (Nat.mod_le n p)
    rw [min_eq_right (by omega : c*(n%p)-x%p ≤ 7*c)]
    have hd := Nat.dvd_sub (dvd_mul_of_dvd_right hn c) hxq
    rw [Nat.mul_sub] at hd
    rwa [show c*n-x-(c*(n%p)-x%p) = c*n-c*(n%p)-(x-x%p) by omega]
  next hbig =>
    have he : (c*(n%p)-x%p+7)/c = n%p := by
      rw [show c*(n%p)-x%p+7 = 7-x%p+c*(n%p) by omega,
        Nat.add_mul_div_left _ _ hc,Nat.div_eq_of_lt (by omega : 7-x%p < c),zero_add]
    rw [he,min_eq_right (by omega : n%p ≤ 7)]
    exact hn

theorem escape {n j x m c b M : ℕ} (h : Fails n j) (hx : Allowed n x)
    (hx' : x+8 ≤ n) (hm : 2 ≤ m) (hc : 1 ≤ c) (hc' : 2*c ≤ m+1)
    (hM0 : 0 < M) (hM : M^1000000 ≤ n^71910) :
    ∃ p ∈ primes n, ¬ top n 8 p ∣ M ∧ ¬ (c*(n%p) - x%p ≡ b [MOD m]) := by
  let f := fun i => projectionValue n x c - projectLabel c (b%m+m*i)
  have hp : 0 < ∏ i ∈ range 5, f i := prod_pos fun _ _ => (bounds hx' hc _).1
  have hu : (∏ i ∈ range 5, f i) ≤ (16*n)^5 :=
    (prod_le_pow_card (range 5) f _ (fun _ _ => (bounds hx' hc _).2)).trans_eq (by rw [card_range])
  by_contra! hall
  have hd : (∏ p ∈ primes n, top n 8 p) ∣ M * ∏ i ∈ range 5, f i := by
    apply all_dvd
    intro p hpr
    by_cases hpm : top n 8 p ∣ M
    · exact dvd_mul_of_dvd_left hpm _
    apply dvd_mul_of_dvd_right
    obtain ⟨ht,_,hn,_,_⟩ := point h.1 h.2.1 h.2.2 hpr
    obtain ⟨hr,hdx⟩ := hx.2 p hpr
    let z := c*(n%p) - x%p
    have hz : z%m = b%m := hall p hpr hpm
    have hl : z < 5*m := by
      have ht' := Nat.mul_le_mul_left c (show n%p ≤ 7 by omega)
      rw [Nat.mul_comm c 7] at ht'
      unfold z
      omega
    have hi : z/m ∈ range 5 := mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega)).mpr hl)
    apply dvd_trans _ (dvd_prod_of_mem f hi)
    unfold f
    rw [← hz,Nat.mod_add_div]
    exact proj_dvd hx' hc ht hr hn hdx
  exact (LineCover.high_with h.1 h.2.1 h.2.2 hM).not_ge
    ((Nat.le_of_dvd (Nat.mul_pos hM0 hp) hd).trans
      (Nat.mul_le_mul_left _ hu))

end Erdos699.Peaks.Eight.JointForm
