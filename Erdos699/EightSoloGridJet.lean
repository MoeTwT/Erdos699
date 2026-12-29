module

public import Erdos699.EightSoloGridJetLead
import Mathlib.Tactic.Ring

/-!
# High-order contact with a quartic at a translated mark

The auxiliary quartic G has no pure Y⁴ coefficient. It can be chosen
with a small multiplier H such that G + HF has no terms of degree below
the truncation order (thirteen for smooth points, seven for double points).
The divisibility statement holds simultaneously on all integral
zeros of F, without choosing a tangent or inverting a derivative.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm.SoloGrid.Contact
open Finset

set_option Elab.async false
set_option maxHeartbeats 2000000

def term (X Y : ℤ) (z : Point) := X^z.1*Y^z.2
def evalF (f : Point → ℤ) (X Y : ℤ) := ∑ z ∈ tri 5, f z * term X Y z
def evalG (g : A → ℤ) (X Y : ℤ) := ∑ u, g u * term X Y u.val

variable {k l r : ℕ}

private def cut (k : ℕ) (X Y : ℤ) (z : Point) : ℤ := if z ∈ tri k then term X Y z else 0

private theorem extract (X Y v : ℤ) (z : Point) :
    (∑ p : J k, (if z = p.val then v else 0) * term X Y p.val) = v * cut k X Y z := by
  by_cases h : z ∈ tri k
  · rw [sum_eq_single_of_mem (⟨z,h⟩ : J k) (mem_univ _), cut,ite_eq_left h,ite_eq_left rfl]
    intro p _ hne
    rw [ite_eq_right (show z ≠ p.val from fun he => hne (Subtype.ext he.symm)),zero_mul]
  rw [cut,ite_eq_right h,mul_zero]
  exact sum_eq_zero fun p _ => by
    rw [ite_eq_right (show z ≠ p.val from fun he => h (he ▸ p.property)),zero_mul]

private theorem left (hk : 5 ≤ k) (X Y : ℤ) (f : Point → ℤ) (u : A) :
    (∑ p : J k, w (l:=l) f p (.inl u) * term X Y p.val) = term X Y u.val := by
  have h := mem_tri.mp (mem_of_mem_erase u.property)
  simp only [w,extract,cut,ite_eq_left (mem_tri.mpr (by omega) : u.val ∈ tri k),one_mul]

private theorem right {X Y q : ℤ} (hx : q ∣ X) (hy : q ∣ Y)
    {f : Point → ℤ} (hf : evalF f X Y = 0) (u : B l) :
    q^k ∣ ∑ p : J k, w f p (.inr u) * term X Y p.val := by
  simp only [w,sum_mul]
  rw [sum_comm]
  simp_rw [extract]
  rw [← sub_zero (∑ z ∈ tri 5, f z * cut k X Y (shift u.val z)),
    ← zero_mul (term X Y u.val), ← hf, evalF, sum_mul,← sum_sub_distrib]
  apply dvd_sum
  intro z _
  have he : f z * term X Y z * term X Y u.val = f z * term X Y (shift u.val z) := by
    simp only [term,shift,pow_add]
    ring
  rw [he,← mul_sub]
  apply dvd_mul_of_dvd_right
  generalize shift u.val z = r
  unfold cut
  split
  · simp
  next h =>
    rw [zero_sub,dvd_neg]
    have hd : k ≤ r.1+r.2 := Nat.le_of_not_lt (fun hl => h (mem_tri.mpr hl))
    apply (pow_dvd_pow q hd).trans
    rw [pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hx _) (pow_dvd_pow_of_dvd hy _)

private theorem contact (hk : 5 ≤ k) {f : Point → ℤ} {c : I l → ℤ} (hz : ∀ p : J k, ∑ i, c i*w f p i = 0)
    (X Y q : ℤ) (hx : q ∣ X) (hy : q ∣ Y) (hf : evalF f X Y = 0) :
    q^k ∣ evalG (fun u => c (.inl u)) X Y := by
  have he : (∑ p : J k, (∑ i, c i*w f p i)*term X Y p.val) = 0 := by
    simp only [hz,zero_mul,sum_const_zero]
  simp only [sum_mul,mul_assoc] at he
  rw [sum_comm,Fintype.sum_sum_type] at he
  simp_rw [← mul_sum,left hk] at he
  unfold evalG
  rw [eq_neg_of_add_eq_zero_left he,dvd_neg]
  exact dvd_sum fun u _ => dvd_mul_of_dvd_right (right hx hy hf u) _

theorem osculate_order {E : ℕ} {f : Point → ℤ} (room : Room l k)
    (hr : r < 5) (hk : l+r ≤ k) (hk' : 5 ≤ k) (ho : ExactOrder f r)
    (hf : ∀ z ∈ tri 5, (f z).natAbs ≤ 2^E) :
    ∃ g : A → ℤ, (∃ z, g z ≠ 0) ∧ (∀ z, (g z).natAbs ≤ 2^((E+11)*91+1)) ∧
      ∀ X Y q : ℤ, q ∣ X → q ∣ Y → evalF f X Y = 0 → q^k ∣ evalG g X Y := by
  obtain ⟨c,hne,hb,hz⟩ := relation (D:=(E+11)*91+1) room (by omega) (w f) (weight_bound hf)
  exact ⟨fun u => c (.inl u),left_nonzero hr hk ho hne hz,fun u => hb (.inl u),contact hk' hz⟩

theorem order_one {f : Point → ℤ} (h0 : f (0,0) = 0)
    (hg : f (1,0) ≠ 0 ∨ f (0,1) ≠ 0) : ExactOrder f 1 := by
  constructor
  · intro z hz
    by_contra! h
    exact hz ((congrArg f (show z = (0,0) by ext <;> dsimp <;> omega)).trans h0)
  rcases hg with hg|hg
  · exact ⟨(1,0),rfl,hg⟩
  exact ⟨(0,1),rfl,hg⟩

theorem osculate {E : ℕ} {f : Point → ℤ} (h0 : f (0,0) = 0)
    (hg : f (1,0) ≠ 0 ∨ f (0,1) ≠ 0) (hf : ∀ z ∈ tri 5, (f z).natAbs ≤ 2^E) :
    ∃ g : A → ℤ, (∃ z, g z ≠ 0) ∧ (∀ z, (g z).natAbs ≤ 2^((E+11)*91+1)) ∧
      ∀ X Y q : ℤ, q ∣ X → q ∣ Y → evalF f X Y = 0 → q^13 ∣ evalG g X Y :=
  osculate_order smooth_room (by decide) (by decide) (by decide) (order_one h0 hg) hf

end Erdos699.Peaks.Eight.JointForm.SoloGrid.Contact
