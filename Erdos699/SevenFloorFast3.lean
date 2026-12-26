module

public import Erdos699.SevenFloorFast2
import all Erdos699.SevenFloorFast2
import all Erdos699.SevenFloorPrune
import all Erdos699.SevenFloorPackedSound
import all Erdos699.SevenFloorMask

/-!
# Packed comparisons with a common slope

The comparison uses only the difference of corresponding digits. Equal
slopes cancel before the size estimate, so each weighted sum may itself
be much larger than a packing digit. The two rounding errors are bounded
by the sums of the weights, independently of the window location.
-/

@[expose] public section
namespace Erdos699.Seven.Analytic.Fast3
open Packed Series Sweep

set_option maxHeartbeats 2200000

def ready (P B : List Term) (r m : ℕ) : Bool :=
  Bands.exactRates P && Bands.exactRates B &&
  (Bands.rate P == r) && (Bands.rate B == r) &&
  decide ((P.map Term.w).sum ≤ m) && decide ((B.map Term.w).sum ≤ m)

private theorem bounds {P B : List Term} {r m : ℕ} (h : ready P B r m = true)
    (N : ℕ) {v : ℕ} (hv : 0 < v) :
    (v*floors P N v ≤ r*N ∧ r*N ≤ v*(floors P N v + m)) ∧
    (v*floors B N v ≤ r*N ∧ r*N ≤ v*(floors B N v + m)) := by
  simp only [ready, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hP,hB⟩,p⟩,b⟩,e⟩,f⟩ := h
  have h₁ := Bands.bound (N:=N) hv hP
  have h₂ := Bands.bound (N:=N) hv hB
  rw [p] at h₁
  rw [b] at h₂
  exact ⟨⟨h₁.1, h₁.2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left e _))⟩,
    ⟨h₂.1, h₂.2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left f _))⟩⟩

private theorem gap_bit {w n L R : ℕ} {f g : ℕ → ℕ}
    (hL : L ≡ encode (2^(w+1)) n f [MOD (2^(w+1))^n])
    (hR : R ≡ encode (2^(w+1)) n g [MOD (2^(w+1))^n])
    (hf : ∀ j < n, f j ≤ 2^w + g j) (hg : ∀ j < n, g j < 2^w + f j)
    {i : ℕ} (hi : i < n) :
    (cmp (2^(w+1)) n (2^w) L R).testBit ((w+1)*i+w) = true ↔ f i ≤ g i := by
  let Q := 2^(w+1)
  have hQ : 1 < Q := Nat.one_lt_two_pow (by omega)
  let z := fun i => 2^w + g i - f i
  have hz (j : ℕ) (hj : j < n) : z j < Q := by
    have h := hg j hj
    have hp := Nat.two_pow_pos w
    unfold z Q
    rw [pow_succ]
    omega
  have he : cmp Q n (2^w) L R ≡ encode Q n z [MOD Q^n] := by
    apply Nat.ModEq.add_right_cancel ((Nat.mod_modEq _ _).trans hL)
    have hp := Nat.mod_lt L (show 0 < Q^n by positivity)
    rw [Series.cmp, Nat.sub_add_cancel (by omega), Nat.modulus_add_modEq_iff,
      enc_add, enc_const hQ]
    apply (hR.add_left _).trans
    rw [enc_add]
    unfold Nat.ModEq
    apply congrArg (· % Q^n)
    apply enc_congr
    intro j hj
    exact (Nat.sub_add_cancel (hf j hj)).symm
  rw [bit_mod he hz hi]
  by_cases h : f i ≤ g i
  · exact iff_of_true (Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
      (by unfold z; omega) (hz i hi)) h
  · rw [Nat.testBit_lt_two_pow (show z i < 2^w by unfold z; have := hf i hi; omega)]
    simp [h]

private theorem gap_le {w n L R d X Y : ℕ} {l r x y : ℕ → ℕ}
    (hL : L ≡ encode (2^(w+1)) n l [MOD (2^(w+1))^n])
    (hR : R ≡ encode (2^(w+1)) n r [MOD (2^(w+1))^n])
    (hX : X ≡ encode (2^(w+1)) n x [MOD (2^(w+1))^n])
    (hY : Y ≡ encode (2^(w+1)) n y [MOD (2^(w+1))^n])
    (hl : ∀ i < n, l i ≤ 2^w + r i) (hr : ∀ i < n, r i + d < 2^w + l i)
    (hx : ∀ i < n, x i < 2^w) (hy : ∀ i < n, y i < 2^w)
    (hm : masks w n L R d X Y = true) {i : ℕ} (hi : i < n) :
    l i ≤ r i + if x i ≤ y i then d else 0 := by
  let Q := 2^(w+1)
  have hQ : 1 < Q := Nat.one_lt_two_pow (by omega)
  have hbit : (2^w * geom Q n).testBit ((w+1)*i+w) = true := by
    rw [enc_const hQ, bit_at (fun j _ => Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self w)) hi]
    exact Nat.testBit_two_pow_self
  have hRd : R + d * geom Q n ≡ encode Q n (fun i => r i + d) [MOD Q^n] := by
    rw [enc_const hQ, ← enc_add]
    exact hR.add_right _
  simp only [masks, beq_iff_eq] at hm
  have h := congrArg (fun t : ℕ => t.testBit ((w+1)*i+w)) hm
  simp only [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true,
    Bool.or_eq_true, show (2^w * geom (2^(w+1)) n).testBit ((w+1)*i+w) = true from hbit,
    true_and] at h
  have ha := (gap_bit hL hRd (fun j hj =>
    (hl j hj).trans (Nat.add_le_add_left (Nat.le_add_right _ d) _)) hr hi).mp h.1
  rcases h.2 with hb | hc
  · exact ((gap_bit hL hR hl (fun j hj => (Nat.le_add_right _ d).trans_lt (hr j hj)) hi).mp hb).trans
      (Nat.le_add_right _ _)
  · rw [ite_eq_left ((cmp_bit hX hY hx hy hi).mp hc)]
    exact ha

noncomputable def window (P B : List Term) (C : List Tail) (x y z d w u v s t m : ℕ) : Bool :=
  decide (m + (C.map Tail.w).sum + d < 2^w) &&
    Fast2.window true P B C x y z d w u v s t

theorem window_sound {P B : List Term} {C : List Tail} {x y z d w u v s t r m : ℕ}
    (hr : ready P B r m = true)
    (h : window P B C x y z d w u v s t m = true) : Covered P B C x y z d u v s t := by
  simp only [window, Fast2.window, Fast2.fireFold_eq (Nat.succ_pos w), Bool.true_or,
    Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hδ, ⟨⟨⟨⟨hu, hv⟩, hX⟩, hY⟩, hm⟩⟩ := h
  refine ⟨hu, hv, fun a ha hb => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ha
  let n := t-s
  have hn : i < n := by unfold n; omega
  have hle (j : ℕ) (hj : j < n) : (s+j)*u ≤ t*u :=
    Nat.mul_le_mul_right u (by unfold n at hj; omega)
  have hQ : 1 < 2^(w+1) := Nat.one_lt_two_pow (by omega)
  have hR := (weights_eq hQ n s u v B).add (charges_eq hQ hu n s v C)
  rw [← add_mul, enc_add] at hR
  have hA := (weights_eq hQ n s u v (phases x y z)).add_right (2 * geom (2^(w+1)) n)
  rw [← add_mul, enc_const hQ n 2, enc_add] at hA
  have hS := jumpsFrom_eq hQ n s u v
  simp only [show ∀ i, u*i = i*u by exact Nat.mul_comm u] at hS
  have hd (j : ℕ) :
      floors P ((s+j)*u) v ≤ floors B ((s+j)*u) v + m ∧
      floors B ((s+j)*u) v ≤ floors P ((s+j)*u) v + m := by
    obtain ⟨hp,hb'⟩ := bounds hr ((s+j)*u) hv
    exact ⟨Nat.le_of_mul_le_mul_left (hp.1.trans hb'.2) hv,
      Nat.le_of_mul_le_mul_left (hb'.1.trans hp.2) hv⟩
  have he := gap_le (d:=d) (weights_eq hQ n s u v P) hR hA hS
    (fun j _ => by
      have hg := (hd j).1
      omega)
    (fun j _ => by
      have hg := (hd j).2
      have hc := costs_le C ((s+j)*u) v
      omega)
    (fun j hj => (Nat.add_le_add_right
      (floors_le _ (hle j hj) v) 2).trans_lt hX)
    (fun j hj => (Nat.div_le_div_right (hle j hj)).trans_lt hY) hm hn
  simp only [atPoint, decide_eq_true_eq]
  simpa only [phases, samples, floors, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
    one_mul, add_zero, add_assoc] using he

noncomputable def band (P B : List Term) (C : List Tail) (a w u s t r m : ℕ) : Bool :=
  decide (m + max (r*u+a) (C.map Tail.w).sum < 2^w) &&
    Fast2.band true P B C a w u s t

theorem endpoints {P B : List Term} {C : List Tail} {a w u s t r m : ℕ}
    (hr : ready P B r m = true)
    (h : band P B C a w u s t r m = true) :
    ∀ i : ℕ, s ≤ i → i < t →
      floors P ((i+1)*u) 1 + a ≤ floors B (i*u) 1 + costs C (i*u) 1 := by
  simp only [band, Fast2.band, Fast2.fireFold_eq (Nat.succ_pos w), Bool.true_or,
    Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hδ, hu, hm⟩ := h
  intro idx hs ht
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hs
  let n := t-s
  have hn : i < n := by unfold n; omega
  have hQ : 1 < 2^(w+1) := Nat.one_lt_two_pow (by omega)
  have hL := (weights_eq hQ n (s+1) u 1 P).add_right (a * geom (2^(w+1)) n)
  rw [← add_mul, enc_const hQ n a, enc_add] at hL
  have hR := (weights_eq hQ n s u 1 B).add (charges_eq hQ hu n s 1 C)
  rw [← add_mul, enc_add] at hR
  have hz : 0 ≡ encode (2^(w+1)) n (fun _ => 0) [MOD (2^(w+1))^n] := by
    simp [encode, Nat.ModEq]
  have hd (j : ℕ) :
      floors P ((s+1+j)*u) 1 ≤ floors B ((s+j)*u) 1 + m + r*u ∧
      floors B ((s+j)*u) 1 ≤ floors P ((s+1+j)*u) 1 + m := by
    have hp := (bounds hr ((s+1+j)*u) (by decide : 0 < 1)).1
    have hb' := (bounds hr ((s+j)*u) (by decide : 0 < 1)).2
    simp only [Nat.one_mul] at hp hb'
    have hd' : r*((s+1+j)*u) = r*((s+j)*u) + r*u := by
      rw [show s+1+j = s+j+1 by omega, Nat.succ_mul, Nat.mul_add]
    omega
  have hw := gap_le (d:=0) hL hR hz hz
    (fun j _ => by
      have hg := (hd j).1
      omega)
    (fun j _ => by
      have hg := (hd j).2
      have hc := costs_le C ((s+j)*u) 1
      omega)
    (fun _ _ => Nat.two_pow_pos _) (fun _ _ => Nat.two_pow_pos _) hm hn
  simp only [ite_self, Nat.add_zero] at hw
  rw [show s+i+1 = s+1+i by omega]
  exact hw

end Erdos699.Seven.Analytic.Fast3
