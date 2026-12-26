module

public import Erdos699.SevenFloorFast3
import all Erdos699.SevenFloorFast3
import all Erdos699.SevenFloorFast2
import all Erdos699.SevenFloorFast
import all Erdos699.SevenFloorPackedSound
import all Erdos699.SevenFloorSeries

/-!
# Direct pulses for frequencies with few jumps

First count the jumps in the window, without reducing the rational
frequency. Short lists of jumps can be added directly. Longer lists
are handled by the periodic packing algorithm. Both branches compute
the same floor sequence after multiplying by the geometric sum.
-/

@[expose] public section
namespace Erdos699.Seven.Analytic.Fast4
open Packed Series Sweep Fast

set_option maxHeartbeats 2200000

abbrev ready := Fast3.ready

def jump (w n s a b : Nat) : Nat :=
  let v := Nat.mul a s
  let h := Nat.div v b
  let c := Nat.mod v b
  let m := Nat.add (Nat.mul a (Nat.sub n 1)) c
  let k := Nat.div m b
  let off := Nat.add (Nat.sub b c) (Nat.sub a 1)
  if Nat.ble k 16 then Nat.add h (row w a b k off) else Fast2.fire w n s a b

def quickFold (w n s u v : Nat) : List Term → Nat
  | [] => 0
  | e :: l => Nat.add (Nat.mul e.w (jump w n s (Nat.mul e.a u) (Nat.mul e.b v))) (quickFold w n s u v l)

private theorem direct {w a b c : ℕ} (hQ : 1 < 2^w)
    (ha : 0 < a) (hb : 0 < b) (hc : c < b) (n : ℕ) :
    row w a b ((a*(n-1)+c)/b) (b-c+(a-1)) * geom (2^w) n ≡
      encode (2^w) n (fun i => (a*i+c)/b) [MOD (2^w)^n] := by
  let k := (a*(n-1)+c)/b
  have hM (i : ℕ) (hi : i < n) : (a*i+c)/b ≤ k :=
    Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left a (show i ≤ n-1 by omega)) c)
  have he := Fast.initial_row ha hb w n c hc k
  rw [Nat.min_self] at he
  rw [← he, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    Series.split_floor ha hb hM, Finset.sum_mul]
  apply Nat.ModEq.sum
  intro j _
  exact ((pulse_eq _ _ _).mul_right _).trans (delay hQ _ _)

private theorem jump_eq {w : ℕ} (hQ : 1 < 2^w) (n s a b : ℕ) :
    jump w n s a b * geom (2^w) n ≡ encode (2^w) n (fun i => a*(s+i)/b) [MOD (2^w)^n] := by
  let c := a*s%b
  let k := (a*(n-1)+c)/b
  change (if Nat.ble k 16 then a*s/b + row w a b k (b-c+(a-1)) else Fast2.fire w n s a b) * _ ≡ _ [MOD _]
  split
  · by_cases ha : a = 0
    · simp [k, c, ha, row, encode, Nat.ModEq]
    by_cases hb : b = 0
    · simp [k, hb, row, encode, Nat.ModEq]
    have ha' := Nat.pos_of_ne_zero ha
    have hb' := Nat.pos_of_ne_zero hb
    rw [add_mul, enc_const hQ]
    apply ((direct hQ ha' hb' (Nat.mod_lt (a*s) hb') n).add_left _).trans
    rw [enc_add]
    unfold Nat.ModEq
    apply congrArg (· % (2^w)^n)
    apply enc_congr
    intro i _
    rw [mul_add a, show a*s+a*i = b*(a*s/b)+(a*i+a*s%b) by
      have := Nat.mod_add_div (a*s) b
      omega, Nat.mul_add_div hb']
  · have hw : 0 < w := Nat.pos_of_ne_zero (by intro e; simp [e] at hQ)
    rw [Fast2.fire_eq hw, Fast.hot_eq]
    exact jumpsFrom_eq hQ n s a b

private theorem quickFold_eq {w : ℕ} (hQ : 1 < 2^w) (n s u v : ℕ) (L : List Term) :
    quickFold w n s u v L * geom (2^w) n ≡
      encode (2^w) n (fun i => floors L ((s+i)*u) v) [MOD (2^w)^n] := by
  induction L with
  | nil => simp [quickFold, encode, floors, Nat.ModEq]
  | cons e L ih =>
    let Q := 2^w
    change (e.w * jump w n s (e.a*u) (e.b*v) + quickFold w n s u v L) * geom Q n ≡
      encode Q n (fun i => e.w*(e.a*((s+i)*u)/(e.b*v)) + floors L ((s+i)*u) v) [MOD Q^n]
    rw [add_mul, mul_assoc, ← enc_add, ← enc_mul]
    simp only [show ∀ i, e.a * ((s+i)*u) = e.a*u*(s+i) by intro i; ac_rfl]
    exact ((jump_eq hQ n s _ _).mul_left _).add ih

noncomputable def window (P B : List Term) (C : List Tail) (x y z d w u v s t m : ℕ) : Bool :=
  let n := t-s
  let Q := 2^(w+1)
  let H := 2^w
  let V := phases x y z
  let a := geom Q n
  let L := quickFold (w+1) n s u v P * a
  let R := (quickFold (w+1) n s u v B + charges Q n s u v C) * a
  let X := (quickFold (w+1) n s u v V + 2) * a
  let Y := jumpsFrom Q n s u v * a
  decide (m + (C.map Tail.w).sum + d < H) &&
    (decide (0 < u) && decide (0 < v) && decide (floors V (t*u) v + 2 < H) &&
      decide (t*u/v < H) && masks w n L R d X Y)

theorem window_sound {P B : List Term} {C : List Tail} {x y z d w u v s t r m : ℕ}
    (hr : ready P B r m = true)
    (h : window P B C x y z d w u v s t m = true) : Covered P B C x y z d u v s t := by
  simp only [window, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hδ, ⟨⟨⟨⟨hu, hv⟩, hX⟩, hY⟩, hm⟩⟩ := h
  refine ⟨hu, hv, fun a ha hb => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ha
  let n := t-s
  have hn : i < n := by unfold n; omega
  have hle (j : ℕ) (hj : j < n) : (s+j)*u ≤ t*u :=
    Nat.mul_le_mul_right u (by unfold n at hj; omega)
  have hQ : 1 < 2^(w+1) := Nat.one_lt_two_pow (by omega)
  have hR := (quickFold_eq hQ n s u v B).add (charges_eq hQ hu n s v C)
  rw [← add_mul, enc_add] at hR
  have hA := (quickFold_eq hQ n s u v (phases x y z)).add_right (2 * geom (2^(w+1)) n)
  rw [← add_mul, enc_const hQ n 2, enc_add] at hA
  have hS := jumpsFrom_eq hQ n s u v
  simp only [show ∀ i, u*i = i*u by exact Nat.mul_comm u] at hS
  have hd (j : ℕ) :
      floors P ((s+j)*u) v ≤ floors B ((s+j)*u) v + m ∧
      floors B ((s+j)*u) v ≤ floors P ((s+j)*u) v + m := by
    obtain ⟨hp,hb'⟩ := Fast3.bounds hr ((s+j)*u) hv
    exact ⟨Nat.le_of_mul_le_mul_left (hp.1.trans hb'.2) hv,
      Nat.le_of_mul_le_mul_left (hb'.1.trans hp.2) hv⟩
  have he := Fast3.gap_le (d:=d) (quickFold_eq hQ n s u v P) hR hA hS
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
  let n := t-s
  let Q := 2^(w+1)
  let g := geom Q n
  let L := (quickFold (w+1) n (s+1) u 1 P + a) * g
  let R := (quickFold (w+1) n s u 1 B + charges Q n s u 1 C) * g
  decide (m + max (r*u+a) (C.map Tail.w).sum < 2^w) &&
    (decide (0 < u) && masks w n L R 0 0 0)

theorem endpoints {P B : List Term} {C : List Tail} {a w u s t r m : ℕ}
    (hr : ready P B r m = true)
    (h : band P B C a w u s t r m = true) :
    ∀ i : ℕ, s ≤ i → i < t →
      floors P ((i+1)*u) 1 + a ≤ floors B (i*u) 1 + costs C (i*u) 1 := by
  simp only [band, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hδ, hu, hm⟩ := h
  intro idx hs ht
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hs
  let n := t-s
  have hn : i < n := by unfold n; omega
  have hQ : 1 < 2^(w+1) := Nat.one_lt_two_pow (by omega)
  have hL := (quickFold_eq hQ n (s+1) u 1 P).add_right (a * geom (2^(w+1)) n)
  rw [← add_mul, enc_const hQ n a, enc_add] at hL
  have hR := (quickFold_eq hQ n s u 1 B).add (charges_eq hQ hu n s 1 C)
  rw [← add_mul, enc_add] at hR
  have hz : 0 ≡ encode (2^(w+1)) n (fun _ => 0) [MOD (2^(w+1))^n] := by
    simp [encode, Nat.ModEq]
  have hd (j : ℕ) :
      floors P ((s+1+j)*u) 1 ≤ floors B ((s+j)*u) 1 + m + r*u ∧
      floors B ((s+j)*u) 1 ≤ floors P ((s+1+j)*u) 1 + m := by
    have hp := (Fast3.bounds hr ((s+1+j)*u) (by decide : 0 < 1)).1
    have hb' := (Fast3.bounds hr ((s+j)*u) (by decide : 0 < 1)).2
    simp only [Nat.one_mul] at hp hb'
    have hd' : r*((s+1+j)*u) = r*((s+j)*u) + r*u := by
      rw [show s+1+j = s+j+1 by omega, Nat.succ_mul, Nat.mul_add]
    omega
  have hw := Fast3.gap_le (d:=0) hL hR hz hz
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

end Erdos699.Seven.Analytic.Fast4
