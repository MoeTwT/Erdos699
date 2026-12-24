module

public import Erdos699.SevenJetGrid
import all Erdos699.SevenTaylor

/-!
# A single integer divisibility test for all low Taylor coefficients

With base B = 2^h, evaluate at offsets B^r and B^(r+1) from the grid point.
The term with Taylor indices i,j has base-B exponent r(i+j)+j.
The exponents below r² are distinct and correspond exactly to i+j < r.
The first nonzero coefficient cannot disappear modulo the next power of B,
because each signed coefficient has absolute value strictly below B.
-/

@[expose] public section
namespace Erdos699.Seven.Jet.Pack
open Finset

def step (m k a b c u : ℕ) := (((u <<< k) + a*u - b*u) + c) &&& (m-1)

def packed (L : List (List ℕ)) (h r s t : ℕ) : ℕ :=
  let m := 2^(h*r*r)
  L.foldr (fun row u => step m (h*r) 0 (8-s) (row.foldr (step m (h*(r+1)) (t-s) (s-t)) 0) u) 0

private theorem step_mod (z k a b c u : ℕ) :
    step (2^z) k a b c u ≡ (2^k+a-b)*u + c [MOD 2^z] := by
  rw [step, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.mul_comm u,
    ← Nat.add_mul, ← Nat.sub_mul]
  exact Nat.mod_modEq _ _

private theorem packed_mod (L : List (List ℕ)) (h r s t : ℕ) :
    packed L h r s t ≡ horner L (2^(h*r)-(8-s)) (2^(h*(r+1))+(t-s)-(s-t)) [MOD 2^(h*r*r)] := by
  induction L with
  | nil => exact Nat.ModEq.refl _
  | cons row L ih =>
    simp only [packed, horner, List.foldr_cons] at ih ⊢
    apply (step_mod _ _ _ _ _ _).trans
    rw [Nat.add_zero]
    apply (ih.mul_left _).add
    induction row with
    | nil => exact Nat.ModEq.refl _
    | cons c row ihr =>
      simp only [List.foldr_cons]
      exact (step_mod _ _ _ _ _ _).trans ((ihr.mul_left _).add (Nat.ModEq.refl _))

private theorem mono_le {a : ℤ} (ha : a.natAbs ≤ 8) (n i : ℕ) :
    (mono a n i).natAbs ≤ 9^n := by
  rw [mono, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  by_cases hi : i ≤ n
  · apply le_trans _ (Nat.pow_le_pow_left (by omega : 1+a.natAbs ≤ 9) n)
    rw [add_pow]
    have hs := single_le_sum
      (f := fun j => (1:ℕ)^j * a.natAbs^(n-j) * n.choose j)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : i < n+1))
    simpa only [one_pow,one_mul,Nat.cast_id] using hs
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.mul_zero]
    exact Nat.zero_le _

private theorem jet_le {L : List Term} {D : ℕ} (hd : degree L D)
    {a b : ℤ} (ha : a.natAbs ≤ 8) (hb : b.natAbs ≤ 8) (i j : ℕ) :
    (jet L a b i j).natAbs ≤ weight L * 9^D := by
  induction L with
  | nil => simp [jet, weight]
  | cons w L ih =>
    have hw := hd w (by simp)
    have hl := ih (fun v hv => hd v (List.mem_cons_of_mem _ hv))
    simp only [jet, weight, List.map_cons, List.sum_cons, Nat.add_mul] at hl ⊢
    apply (Int.natAbs_add_le _ _).trans
    apply Nat.add_le_add _ hl
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul]
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul (mono_le ha _ _) (mono_le hb _ _)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hw

private def slot (r : ℕ) (z : ℕ × ℕ) := r*(z.1+z.2)+z.2

private theorem small_slot {r : ℕ} {z : ℕ × ℕ} :
    slot r z < r*r ↔ z.1+z.2 < r := by
  unfold slot
  constructor
  · intro h
    by_contra! ho
    have := Nat.mul_le_mul_left r ho
    omega
  · intro h
    have h1 := Nat.mul_le_mul_left r (show z.1+z.2+1 ≤ r by omega)
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega

private theorem slot_inj {r : ℕ} {z w : ℕ × ℕ} (hz : slot r z < r*r)
    (hs : slot r w = slot r z) : w = z := by
  have hw := small_slot.mp (hs.trans_lt hz)
  have hu := small_slot.mp hz
  unfold slot at hs
  have he : w.1+w.2 = z.1+z.2 := by
    rcases lt_trichotomy (w.1+w.2) (z.1+z.2) with h|h|h
    · have h0 := Nat.mul_le_mul_left r (show w.1+w.2+1 ≤ z.1+z.2 by omega)
      rw [Nat.mul_add, Nat.mul_one] at h0
      omega
    · exact h
    · have h0 := Nat.mul_le_mul_left r (show z.1+z.2+1 ≤ w.1+w.2 by omega)
      rw [Nat.mul_add, Nat.mul_one] at h0
      omega
  rw [he] at hs
  exact Prod.ext (by omega) (by omega)

private theorem unpack {r : ℕ} {B : ℤ} {S : Finset (ℕ × ℕ)} {f : ℕ × ℕ → ℤ}
    (hb : B ≠ 0) (hc : ∀ z, (f z).natAbs < B.natAbs)
    (hp : B^(r*r) ∣ ∑ z ∈ S, f z * B^(slot r z))
    (z : ℕ × ℕ) (hz : z ∈ S) (hs : slot r z < r*r) : f z = 0 := by
  suffices ∀ k, ∀ w ∈ S, slot r w = k → k < r*r → f w = 0 from this _ _ hz rfl hs
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro w hw he hk
    have hd := (pow_dvd_pow B (show k+1 ≤ r*r by omega)).trans hp
    rw [← add_sum_erase S _ hw] at hd
    have hrest : B^(k+1) ∣ ∑ u ∈ S.erase w, f u * B^(slot r u) := by
      apply dvd_sum
      intro u hu
      obtain ⟨hne,hum⟩ := mem_erase.mp hu
      rcases lt_trichotomy (slot r u) k with h|h|h
      · rw [ih _ h u hum rfl (h.trans hk), zero_mul]
        exact dvd_zero _
      · exact (hne (slot_inj (he.trans_lt hk) (h.trans he.symm))).elim
      · exact dvd_mul_of_dvd_right (pow_dvd_pow B h) _
    have hv := dvd_sub hd hrest
    rw [add_sub_cancel_right, he, pow_succ', mul_dvd_mul_iff_right (pow_ne_zero k hb)] at hv
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hv (hc _)

private theorem recover {L : List Term} {a b : ℤ} {D r : ℕ} {B : ℤ}
    (hd : degree L D) (hb : B ≠ 0) (hw : weight L * 9^D < B.natAbs)
    (ha : a.natAbs ≤ 8) (hc : b.natAbs ≤ 8)
    (hp : B^(r*r) ∣ evaluate L (B^r+a) (B^(r+1)+b)) (i j : ℕ) (hi : i+j < r) :
    jet L a b i j = 0 := by
  have hd' : degree L (D+r) := fun w hw => (hd w hw).trans (Nat.le_add_right _ _)
  let S := range (D+r+1) ×ˢ range (D+r+1)
  let f := fun z : ℕ × ℕ => jet L a b z.1 z.2
  have hs : B^(r*r) ∣ ∑ z ∈ S, f z * B^(slot r z) := by
    rw [expansion hd'] at hp
    unfold S
    rw [sum_product]
    have hid (u v : ℕ) : B^(r*(u+v)+v) = (B^r)^u * (B^(r+1))^v := by
      rw [←pow_mul, ←pow_mul, ←pow_add]
      congr 1
      ring
    simp only [f, slot, hid]
    exact hp
  exact unpack hb (fun z => (jet_le hd ha hc z.1 z.2).trans_lt hw) hs (i,j)
    (mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),mem_range.mpr (by dsimp; omega)⟩)
    (small_slot.mpr hi)

/-- Batched test for the low-order Taylor coefficients at the skew grid point. -/
theorem valid_of_packed {L : List (List ℕ)} {D h r s t : ℕ}
    (hd : degree (terms L) D) (hb : weight (terms L) * 9^D < 2^h)
    (hst : s+t < 7) (hh : 3 ≤ h) (hp : packed L h r s t = 0) :
    Jet.valid (terms L) s (t+8-s) r = true := by
  simp only [Jet.valid, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro i hi j hj
  have hr : 0 < r := by omega
  have ha : 8 ≤ 2^(h*r) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (hh.trans (Nat.le_mul_of_pos_right _ hr))
  have hd' : 8 ≤ 2^(h*(r+1)) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (hh.trans (Nat.le_mul_of_pos_right _ (by omega)))
  have he := (packed_mod L h r s t).symm
  rw [hp, Nat.modEq_zero_iff_dvd, horner_eval, ← Int.natCast_dvd_natCast,
    cast_eval (by omega) (by omega)] at he
  let B : ℤ := ↑((2:ℕ)^h)
  have hx : ((↑(2^(h*r)-(8-s)+8 : ℕ) : ℤ)-8) = B^r+((s:ℤ)-8) := by
    dsimp only [B]
    rw [← Nat.cast_pow, ← pow_mul]
    omega
  have hy : ((↑(2^(h*(r+1))+(t-s)-(s-t)+8 : ℕ) : ℤ)-8) =
      B^(r+1)+((↑(t+8-s) : ℤ)-8) := by
    dsimp only [B]
    rw [← Nat.cast_pow, ← pow_mul]
    omega
  have hm : (↑((2:ℕ)^(h*r*r)) : ℤ) = B^(r*r) := by
    dsimp only [B]
    rw [← Nat.cast_pow, ← pow_mul, Nat.mul_assoc]
  rw [hx,hy,hm] at he
  apply recover hd (by dsimp [B]; positivity) _ (by omega) (by omega) he i j (by omega)
  simpa only [B, Int.natAbs_natCast] using hb

end Erdos699.Seven.Jet.Pack
