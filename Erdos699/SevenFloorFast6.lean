module

public import Erdos699.SevenFloorFast5
import all Erdos699.SevenFloorFast5
import all Erdos699.SevenFloorFast4
import all Erdos699.SevenFloorFast3
import all Erdos699.SevenFloorPackedSound

/-!
# Fixed slopes over a whole axis

A common bound on the denominators allows rounding at the absolute
sample index. All rows therefore use a single packed progression.
Keeping the integer parts in their original high bits lets the entire
weighted sum share one final right shift.
-/

@[expose] public section
namespace Erdos699.Seven.Analytic.Fast6
open Packed Series Sweep Fast
set_option maxHeartbeats 2200000

def valid (L : List Term) (D : Nat) : Bool :=
  L.all fun e => decide (0 < e.b ∧ e.a ≤ e.b ∧ e.b ≤ D)

def ready (P B : List Term) (r m D : Nat) : Bool :=
  Fast3.ready P B r m && valid P D && valid B D

def span (w k D u v t : Nat) : Bool :=
  decide (k ≤ w) && decide ((t+1)*(D*v) ≤ 2^k) && decide (u*t < 2^(w-k))

def fixed (w k n s u v a b : Nat) : Nat :=
  let Q := p2 w 1
  let G := geom Q n
  let R := p2 k 1
  let F := Nat.mul (Nat.sub Q R) G
  let J := Nat.add (Fast5.ramp Q n) (Nat.mul s G)
  let d := Nat.mul b v
  let A := Nat.div (Nat.add (Nat.mul a (Nat.mul u R)) (Nat.sub d 1)) d
  Nat.land (Nat.mul A J) F

def scaleFold (w k n s u v : Nat) : List Term → Nat
  | [] => 0
  | e :: l => Nat.add (Nat.mul e.w (fixed w k n s u v e.a e.b)) (scaleFold w k n s u v l)

def total (w k n s u v : Nat) (L : List Term) : Nat :=
  Nat.shiftRight (scaleFold w k n s u v L) k

private theorem keep_high (x y k : Nat) :
    x &&& (y * 2^k) = ((x >>> k) &&& y) * 2^k := by
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases h : j ≥ k
  · simp only [decide_eq_true h, Bool.true_and, Nat.add_sub_of_le h]
  · simp only [decide_eq_false h, Bool.false_and, Bool.and_false]

private theorem fixed_eq {w k D n s u v t a b : Nat}
    (hQ : 1 < 2^w) (hv : 0 < v) (hz : span w k D u v t = true)
    (hs : ∀ i < n, s+i ≤ t) (he : 0 < b ∧ a ≤ b ∧ b ≤ D) :
    fixed w k n s u v a b =
      encode (2^w) n (fun i => a*u*(s+i)/(b*v)) * 2^k := by
  simp only [span, Bool.and_eq_true, decide_eq_true_eq] at hz
  obtain ⟨⟨hk,hR⟩,hf⟩ := hz
  let d := b*v
  let R := 2^k
  let A := (a*(u*R)+(d-1))/d
  have hd : 0 < d := Nat.mul_pos he.1 hv
  have hB : (t+1)*d ≤ R :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he.2.2)).trans hR
  have hA : A ≤ u*R := by
    apply Nat.le_of_lt_succ
    unfold A
    rw [Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]
    have hl : a ≤ d := he.2.1.trans (Nat.le_mul_of_pos_right _ hv)
    have hh := Nat.mul_le_mul_right (u*R) hl
    rw [Nat.mul_comm d] at hh
    omega
  have hsmall (i : Nat) (hi : i < n) : A*(id i+s) < 2^w := by
    have hle : id i+s ≤ t := by rw [Nat.add_comm]; exact hs i hi
    calc
      _ ≤ (u*R)*t := Nat.mul_le_mul hA hle
      _ = (u*t)*R := Nat.mul_right_comm _ _ _
      _ < 2^(w-k)*2^k := Nat.mul_lt_mul_of_pos_right hf (Nat.two_pow_pos _)
      _ = 2^w := by rw [← Nat.pow_add, Nat.sub_add_cancel hk]
  have hmask : (2^w-2^k) * geom (2^w) n = ((2^(w-k)-1) * geom (2^w) n) * 2^k := by
    conv_rhs => rw [Nat.mul_right_comm _ (geom _ _), Nat.sub_mul, Nat.one_mul,
      ← Nat.pow_add, Nat.sub_add_cancel hk]
  simp only [fixed, Fast5.p2one]
  change (A * (Fast5.ramp (2^w) n + s * geom (2^w) n)) &&&
    ((2^w-2^k)*geom (2^w) n) = _
  rw [hmask, keep_high, Fast5.ramp_eq hQ, enc_const hQ n s, enc_add, enc_mul,
    Fast5.extract hk hsmall]
  apply congrArg (· * 2^k)
  apply enc_congr
  intro i hi
  have hlt : s+i < t+1 := Nat.lt_succ_of_le (hs i hi)
  have hh := Fast5.round_eq (a:=a*u) (c:=0) (Nat.two_pow_pos k) hB hlt
  rw [Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt (show d-1 < d by omega),
    Nat.add_zero, Nat.add_zero, Nat.mul_assoc a] at hh
  rw [Nat.add_comm (id i) s]
  exact hh

private theorem scale_eq {w k D n s u v t : Nat} {L : List Term}
    (hQ : 1 < 2^w) (hv : 0 < v) (hz : span w k D u v t = true)
    (hs : ∀ i < n, s+i ≤ t) (he : valid L D = true) :
    scaleFold w k n s u v L =
      encode (2^w) n (fun i => floors L ((s+i)*u) v) * 2^k := by
  induction L with
  | nil => simp [scaleFold, encode, floors]
  | cons e L ih =>
    simp only [valid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at he
    change e.w * fixed w k n s u v e.a e.b + scaleFold w k n s u v L =
      encode (2^w) n (fun i => e.w*(e.a*((s+i)*u)/(e.b*v)) + floors L ((s+i)*u) v) * 2^k
    rw [fixed_eq hQ hv hz hs he.1, ih he.2, ← Nat.mul_assoc, ← Nat.add_mul, enc_mul, enc_add]
    simp only [show ∀ i, e.a * ((s+i)*u) = e.a*u*(s+i) by intro i; ac_rfl]

private theorem total_eq {w k D n s u v t : Nat} {L : List Term}
    (hQ : 1 < 2^w) (hv : 0 < v) (hz : span w k D u v t = true)
    (hs : ∀ i < n, s+i ≤ t) (he : valid L D = true) :
    total w k n s u v L ≡ encode (2^w) n (fun i => floors L ((s+i)*u) v) [MOD (2^w)^n] := by
  change (scaleFold w k n s u v L >>> k) ≡ _ [MOD _]
  rw [scale_eq hQ hv hz hs he, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

noncomputable def window (P B : List Term) (C : List Tail) (x y z d w u v s t m k D : ℕ) : Bool :=
  let n := t-s
  let Q := 2^(w+1)
  let H := 2^w
  let V := phases x y z
  let a := geom Q n
  let L := total (w+1) k n s u v P
  let R := total (w+1) k n s u v B + charges Q n s u v C * a
  let X := (Fast4.quickFold (w+1) n s u v V + 2) * a
  let Y := jumpsFrom Q n s u v * a
  span (w+1) k D u v t && decide (m + (C.map Tail.w).sum + d < H) &&
    (decide (0 < u) && decide (0 < v) && decide (floors V (t*u) v + 2 < H) &&
      decide (t*u/v < H) && masks w n L R d X Y)

theorem window_sound {P B : List Term} {C : List Tail} {x y z d w u v s t r m k D : ℕ}
    (hr : ready P B r m D = true)
    (h : window P B C x y z d w u v s t m k D = true) : Covered P B C x y z d u v s t := by
  simp only [window, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [ready, Bool.and_eq_true] at hr
  obtain ⟨⟨hr,hP⟩,hB⟩ := hr
  obtain ⟨⟨hz,hδ⟩, ⟨⟨⟨⟨hu, hv⟩, hX⟩, hY⟩, hm⟩⟩ := h
  refine ⟨hu, hv, fun a ha hb => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ha
  let n := t-s
  have hn : i < n := by unfold n; omega
  have hle (j : ℕ) (hj : j < n) : (s+j)*u ≤ t*u :=
    Nat.mul_le_mul_right u (by unfold n at hj; omega)
  have hQ : 1 < 2^(w+1) := Nat.one_lt_two_pow (by omega)
  have ht (j : ℕ) (hj : j < n) : s+j ≤ t := by unfold n at hj; omega
  have hR := (total_eq hQ hv hz ht hB).add (charges_eq hQ hu n s v C)
  rw [enc_add] at hR
  have hA := (Fast4.quickFold_eq hQ n s u v (phases x y z)).add_right (2 * geom (2^(w+1)) n)
  rw [← add_mul, enc_const hQ n 2, enc_add] at hA
  have hS := jumpsFrom_eq hQ n s u v
  simp only [show ∀ i, u*i = i*u by exact Nat.mul_comm u] at hS
  have hd (j : ℕ) :
      floors P ((s+j)*u) v ≤ floors B ((s+j)*u) v + m ∧
      floors B ((s+j)*u) v ≤ floors P ((s+j)*u) v + m := by
    obtain ⟨hp,hb'⟩ := Fast3.bounds hr ((s+j)*u) hv
    exact ⟨Nat.le_of_mul_le_mul_left (hp.1.trans hb'.2) hv,
      Nat.le_of_mul_le_mul_left (hb'.1.trans hp.2) hv⟩
  have he := Fast3.gap_le (d:=d) (total_eq hQ hv hz ht hP) hR hA hS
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


noncomputable def band (P B : List Term) (C : List Tail) (a w u s t r m k D : ℕ) : Bool :=
  let n := t-s
  let Q := 2^(w+1)
  let g := geom Q n
  let L := total (w+1) k n (s+1) u 1 P + a * g
  let R := total (w+1) k n s u 1 B + charges Q n s u 1 C * g
  span (w+1) k D u 1 t && decide (m + max (r*u+a) (C.map Tail.w).sum < 2^w) &&
    (decide (0 < u) && masks w n L R 0 0 0)

theorem endpoints {P B : List Term} {C : List Tail} {a w u s t r m k D : ℕ}
    (hr : ready P B r m D = true)
    (h : band P B C a w u s t r m k D = true) :
    ∀ i : ℕ, s ≤ i → i < t →
      floors P ((i+1)*u) 1 + a ≤ floors B (i*u) 1 + costs C (i*u) 1 := by
  simp only [band, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [ready, Bool.and_eq_true] at hr
  obtain ⟨⟨hr,hP⟩,hB⟩ := hr
  obtain ⟨⟨hz,hδ⟩, hu, hm⟩ := h
  intro idx hs ht
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hs
  let n := t-s
  have hn : i < n := by unfold n; omega
  have hQ : 1 < 2^(w+1) := Nat.one_lt_two_pow (by omega)
  have hc : a * geom (2^(w+1)) n ≡ encode (2^(w+1)) n (fun _ => a) [MOD (2^(w+1))^n] := by
    rw [enc_const hQ]
  have ht (j : ℕ) (hj : j < n) : s+1+j ≤ t := by unfold n at hj; omega
  have ht' (j : ℕ) (hj : j < n) : s+j ≤ t := by unfold n at hj; omega
  have hL := (total_eq hQ (by decide : 0 < 1) hz ht hP).add hc
  rw [enc_add] at hL
  have hR := (total_eq hQ (by decide : 0 < 1) hz ht' hB).add (charges_eq hQ hu n s 1 C)
  rw [enc_add] at hR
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

end Erdos699.Seven.Analytic.Fast6
