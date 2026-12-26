module

public import Erdos699.SevenFloorBands

/-!
# Accelerating the packed floor checks

A pulse contributes exactly when its position is strictly less than the
number of digits. We count those positions in advance and move the numerator
of the next position forward by a fixed step. Eight pulses at a time can be
added with shifts. The two equality lemmas allow the existing verification
theorems to use this form by rewriting a Boolean check.
-/

@[expose] public section
namespace Erdos699.Seven.Analytic.Fast
open Packed Series

set_option maxHeartbeats 1800000

def p2 (w k : Nat) := Nat.shiftLeft 1 (Nat.mul w k)

def emit (w a c : Nat) := Nat.shiftLeft 1 (Nat.mul w (Nat.div c a))
def row (w a b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | j+1, c => Nat.add (emit w a c) (row w a b j (Nat.add c b))

def row8 (w a b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | j+1, c0 =>
    let c1 := Nat.add c0 b
    let c2 := Nat.add c1 b
    let c3 := Nat.add c2 b
    let c4 := Nat.add c3 b
    let c5 := Nat.add c4 b
    let c6 := Nat.add c5 b
    let c7 := Nat.add c6 b
    Nat.add (Nat.add (Nat.add (Nat.add (emit w a c0) (emit w a c1)) (Nat.add (emit w a c2) (emit w a c3))) (Nat.add (Nat.add (emit w a c4) (emit w a c5)) (Nat.add (emit w a c6) (emit w a c7)))) (row8 w a b j (Nat.add c7 b))

def sum8 (w a b k c : Nat) : Nat :=
  if Nat.ble k 7 then row w a b k c else
    let q := Nat.div k 8
    Nat.add (row8 w a b q c) (row w a b (Nat.mod k 8) (Nat.add c (Nat.mul (Nat.mul 8 q) b)))

def hot (f : Nat → Nat → Nat → Nat → Nat → Nat) (w n s a b : Nat) : Nat :=
  let g := Nat.gcd a b
  let A := Nat.div a g
  let B := Nat.div b g
  let v := Nat.mul A s
  let c := Nat.mod v B
  let off := Nat.add (Nat.sub B c) (Nat.sub A 1)
  let h := Nat.div v B
  if Nat.beq A 0 || Nat.beq B 0 then 0 else
    let k := Nat.min A (Nat.div (Nat.add (Nat.mul A (Nat.sub n 1)) c) B)
    if Nat.blt n B then
      Nat.add h (f w A B k off)
    else
      let p := Nat.sub (p2 w (Nat.mul B (Nat.add (Nat.div n B) 1))) 1
      let q := Nat.sub (p2 w B) 1
      Nat.add h (Nat.mod (Nat.mul (Nat.div p q) (f w A B k off)) (p2 w n))

def hotFold (f : Nat → Nat → Nat → Nat → Nat → Nat) (w n s u v : Nat) : List Term → Nat
  | [] => 0
  | e :: l => Nat.add (Nat.mul e.w (hot f w n s (Nat.mul e.a u) (Nat.mul e.b v))) (hotFold f w n s u v l)

private theorem row_add (w a b k j c : Nat) :
    row w a b (k+j) c = row w a b k c + row w a b j (c+k*b) := by
  induction k generalizing c with
  | zero => simp [row]
  | succ k ih =>
    rw [Nat.succ_add, Nat.succ_mul, row, row]
    change emit w a c + row w a b (k+j) (c+b) =
      emit w a c + row w a b k (c+b) + row w a b j (c + (k*b+b))
    rw [ih, show c + b + k*b = c + (k*b+b) by omega, Nat.add_assoc (emit w a c)]

private theorem row8_eq (w a b k c : Nat) :
    row8 w a b k c = row w a b (8*k) c := by
  induction k generalizing c with
  | zero => simp [row8, row]
  | succ k ih =>
    rw [Nat.mul_succ, row8]
    have h (x y z : Nat) : Nat.add (Nat.add x y) z = Nat.add x (Nat.add y z) := Nat.add_assoc _ _ _
    simp only [row, ih, h]

private theorem sum8_eq (w a b k c : Nat) : sum8 w a b k c = row w a b k c := by
  unfold sum8
  split
  · rfl
  · change row8 w a b (k/8) c + row w a b (k%8) (c + 8*(k/8)*b) = _
    rw [row8_eq, ← row_add, Nat.div_add_mod]

private theorem emit_eq (w a c : Nat) : emit w a c = (2^w)^(c/a) := by
  change 1 <<< (w*(c/a)) = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_mul]

private theorem cut_lt {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (c n j : Nat) (hc : c < b) :
    cut a b c j < n ↔ j < (a*(n-1)+c)/b := by
  cases n with
  | zero => simp [Nat.div_eq_of_lt hc]
  | succ n =>
    rw [Nat.succ_sub_one, cut, Nat.div_lt_iff_lt_mul ha, Nat.succ_mul n,
      Nat.mul_comm n]
    have hh : j < (a*n+c)/b ↔ (j+1)*b ≤ a*n+c := Nat.le_div_iff_mul_le hb
    rw [hh]
    omega

private theorem initial_row {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (w n c : Nat) (hc : c < b) (m : Nat) :
    ((List.range m).map fun j => pulse (2^w) n (cut a b c j)).sum =
    row w a b (min m ((a*(n-1)+c)/b)) (b-c+(a-1)) := by
  induction m with
  | zero => simp [row]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, pulse]
    simp only [cut_lt ha hb c n m hc]
    split
    next hm =>
      rw [Nat.min_eq_left (Nat.le_of_lt hm), Nat.min_eq_left hm, row_add w a b m 1]
      have hh : row w a b 1 (b-c+(a-1)+m*b) = (2^w)^(cut a b c m) := by
        change emit w a (b-c+(a-1)+m*b) + 0 = _
        rw [Nat.add_zero, emit_eq, cut, Nat.succ_mul,
          show b-c+(a-1)+m*b = m*b+b-c+(a-1) by omega]
      rw [hh]
    next hm =>
      rw [Nat.min_eq_right (Nat.le_of_not_gt hm),
        Nat.min_eq_right (Nat.le_trans (Nat.le_of_not_gt hm) (Nat.le_succ m)), Nat.add_zero]

private theorem initial_eq {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (w n c : Nat) (hc : c < b) :
    initial (2^w) n a b c =
    sum8 w a b (min a ((a*(n-1)+c)/b)) (b-c+(a-1)) := by
  have hl := Nat.div_le_div_right (c:=b) (Nat.add_le_add_right
    (Nat.mul_le_mul_left a (Nat.sub_le n 1)) c)
  rw [initial, initial_row ha hb w n c hc, Nat.min_assoc, Nat.min_eq_right hl, sum8_eq]

private theorem p2_eq (w n : Nat) : p2 w n = (2^w)^n := by
  change 1 <<< (w*n) = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_mul]

theorem hot_eq (w n s a b : Nat) :
    hot sum8 w n s a b = jumpsFrom (2^w) n s a b := by
  let A := a / a.gcd b
  let B := b / a.gcd b
  let c := A*s % B
  change (if Nat.beq A 0 || Nat.beq B 0 then 0 else
    (if Nat.blt n B then A*s/B + sum8 w A B (min A ((A*(n-1)+c)/B)) (B-c+(A-1))
     else A*s/B + ((p2 w (B*(n/B+1))-1)/(p2 w B-1) *
       sum8 w A B (min A ((A*(n-1)+c)/B)) (B-c+(A-1))) % p2 w n)) =
    (if A = 0 ∨ B = 0 then 0 else A*s/B + jumpsRaw (2^w) n A B c)
  simp only [Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq]
  split
  · rfl
  next h =>
    have ha : 0 < A := Nat.pos_of_ne_zero (fun he => h (Or.inl he))
    have hb : 0 < B := Nat.pos_of_ne_zero (fun he => h (Or.inr he))
    have hc : c < B := Nat.mod_lt _ hb
    rw [jumpsRaw, initial_eq ha hb w n c hc]
    split
    · rfl
    · rw [p2_eq, p2_eq, p2_eq, Nat.pow_mul (2^w) B (n/B+1), geom]

theorem hotFold_eq (w n s u v : Nat) (L : List Term) :
    hotFold sum8 w n s u v L = weights (2^w) n s u v L := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    change e.w * hot sum8 w n s (e.a*u) (e.b*v) + hotFold sum8 w n s u v L = _
    rw [hot_eq, ih, weights, weights, List.map_cons, List.sum_cons]

def window (P B : List Term) (C : List Tail) (x y z d w u v s t : ℕ) : Bool :=
  let n := t-s
  let Q := 2^(w+1)
  let H := 2^w
  let V := phases x y z
  let a := geom Q n
  let L := hotFold sum8 (w+1) n s u v P * a
  let R := (hotFold sum8 (w+1) n s u v B + charges Q n s u v C) * a
  let X := (hotFold sum8 (w+1) n s u v V + 2) * a
  let Y := jumpsFrom Q n s u v * a
  decide (0 < u) && decide (0 < v) &&
  decide (floors P (t*u) v < H) &&
  decide (floors B (t*u) v + (C.map Tail.w).sum + d < H) &&
  decide (floors V (t*u) v + 2 < H) && decide (t*u/v < H) &&
  masks w n L R d X Y

theorem window_eq (P B : List Term) (C : List Tail) (x y z d w u v s t : Nat) :
    window P B C x y z d w u v s t = Packed.window P B C x y z d w u v s t := by
  simp only [window, Packed.window, hotFold_eq]

def band (P B : List Term) (C : List Tail) (a w u s t : ℕ) : Bool :=
  let n := t-s
  let Q := 2^(w+1)
  let H := 2^w
  let g := geom Q n
  let L := (hotFold sum8 (w+1) n (s+1) u 1 P + a) * g
  let R := (hotFold sum8 (w+1) n s u 1 B + charges Q n s u 1 C) * g
  decide (0 < u) && decide (floors P (t*u) 1 + a < H) &&
    decide (floors B (t*u) 1 + (C.map Tail.w).sum < H) &&
    masks w n L R 0 0 0

theorem band_eq (P B : List Term) (C : List Tail) (a w u s t : Nat) :
    band P B C a w u s t = Bands.check P B C a w u s t := by
  simp only [band, Bands.check, hotFold_eq]

end Erdos699.Seven.Analytic.Fast
