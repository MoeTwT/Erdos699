module

public import Erdos699.SevenFloorFast
public import Erdos699.SevenFloorPrune
import all Erdos699.SevenFloorPrune

/-!
# Repeated blocks and shared size bounds for packed floor checks

Replicate the nonzero part of a period by doubling and shifting. If the
checked rates of both lists give a sufficiently small bound on the last
digit, the full list need only be scanned once per window. If this bound
is inconclusive the ordinary endpoint inequalities are checked instead.
-/

@[expose] public section
namespace Erdos699.Seven.Analytic.Fast2
open Packed Series Fast

set_option maxHeartbeats 2200000

def tile (z k : Nat) : Nat → Nat → Nat
  | 0, m => Nat.mul z (Nat.div (Nat.sub (p2 k m) 1) (Nat.sub (p2 k 1) 1))
  | f+1, m =>
    if Nat.beq m 1 then z else
      let j := Nat.div m 2
      let y := tile z k f j
      let t := Nat.add y (Nat.shiftLeft y (Nat.mul k j))
      if Nat.beq (Nat.mod m 2) 0 then t else Nat.add z (Nat.shiftLeft t k)

def fire (w n s a b : Nat) : Nat :=
  let g := Nat.gcd a b
  let A := Nat.div a g
  let B := Nat.div b g
  let v := Nat.mul A s
  let c := Nat.mod v B
  let off := Nat.add (Nat.sub B c) (Nat.sub A 1)
  let h := Nat.div v B
  if Nat.beq A 0 || Nat.beq B 0 then 0 else
    if Nat.blt n B then
      let k := Nat.div (Nat.add (Nat.mul A (Nat.sub n 1)) c) B
      Nat.add h (sum8 w A B k off)
    else
      let k := Nat.min A (Nat.div (Nat.add (Nat.mul A (Nat.sub n 1)) c) B)
      let z := sum8 w A B k off
      let z' := tile z (Nat.mul w B) 16 (Nat.add (Nat.div n B) 1)
      Nat.add h (Nat.land z' (Nat.sub (p2 w n) 1))

def fireFold (w n s u v : Nat) : List Term → Nat
  | [] => 0
  | e :: l => Nat.add (Nat.mul e.w (fire w n s (Nat.mul e.a u) (Nat.mul e.b v))) (fireFold w n s u v l)

def simple (N q : Nat) : List Term → Nat
  | [] => 0
  | e :: l => Nat.add (Nat.mul e.w (Nat.div (Nat.mul e.a N) (Nat.mul e.b q))) (simple N q l)

private theorem p2_eq' (w n : Nat) : p2 w n = (2^w)^n := by
  change 1 <<< (w*n) = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_mul]

private theorem geom_binary {z k : Nat} (h1 : geom (2^k) 1 = 1)
    (ha : ∀ i j, geom (2^k) (i+j) = geom (2^k) i + (2^k)^i * geom (2^k) j)
    (f m : Nat) : tile z k f m = geom (2^k) m * z := by
  have shift (x r : Nat) : Nat.shiftLeft x (k*r) = (2^k)^r * x := by
    change x <<< (k*r) = _
    rw [Nat.shiftLeft_eq, Nat.pow_mul, Nat.mul_comm]
  induction f generalizing m with
  | zero =>
    change z * ((p2 k m-1)/(p2 k 1-1)) = _
    rw [p2_eq', p2_eq', Nat.pow_one, Nat.mul_comm, geom]
  | succ f ih =>
    rw [tile]
    simp only [Nat.beq_eq]
    split
    next h => rw [h,h1,Nat.one_mul]
    next =>
      let j := m / 2
      let r := tile z k f j
      have hd : Nat.add r (Nat.shiftLeft r (Nat.mul k j)) = geom (2^k) (j+j)*z := by
        change r + Nat.shiftLeft r (k*j) = _
        rw [shift, ha, Nat.add_mul, Nat.mul_assoc]
        unfold r
        rw [ih]
      change (if m%2 = 0 then Nat.add r (Nat.shiftLeft r (Nat.mul k j))
        else z + Nat.shiftLeft (Nat.add r (Nat.shiftLeft r (Nat.mul k j))) k) = _
      rw [hd]
      split
      next h => rw [show j+j=m by unfold j; omega]
      next h =>
        have hm : m = 1+(j+j) := by unfold j; omega
        have hs (x : Nat) : Nat.shiftLeft x k = 2^k*x := by
          change x <<< k = _
          rw [Nat.shiftLeft_eq, Nat.mul_comm]
        rw [hs, hm, ha 1 (j+j), h1, Nat.pow_one, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]

private theorem fire_eq_aux {w : Nat}
    (tile_ok : ∀ z b m, 0 < b → tile z (w*b) 16 m = geom ((2^w)^b) m*z)
    (n s a b : Nat) : fire w n s a b = hot sum8 w n s a b := by
  let A := a / a.gcd b
  let B := b / a.gcd b
  let c := A*s%B
  let k := (A*(n-1)+c)/B
  let off := B-c+(A-1)
  change (if Nat.beq A 0 || Nat.beq B 0 then 0 else
    if Nat.blt n B then A*s/B + sum8 w A B k off
    else A*s/B + (tile (sum8 w A B (min A k) off) (w*B) 16 (n/B+1) &&& (p2 w n - 1))) =
    (if Nat.beq A 0 || Nat.beq B 0 then 0 else
    if Nat.blt n B then A*s/B + sum8 w A B (min A k) off
    else A*s/B + ((p2 w (B*(n/B+1))-1)/(p2 w B-1) * sum8 w A B (min A k) off) % p2 w n)
  simp only [Bool.or_eq_true,Nat.beq_eq,Nat.blt_eq]
  split
  · rfl
  next h =>
    have hb : 0 < B := Nat.pos_of_ne_zero (fun he => h (Or.inr he))
    split
    next hn =>
      have hc : c < B := Nat.mod_lt _ hb
      have hk : k ≤ A := by
        have hm := Nat.mul_le_mul_left A (show n-1 ≤ B by omega)
        apply Nat.le_of_lt_succ
        change (A*(n-1)+c)/B < A+1
        rw [Nat.div_lt_iff_lt_mul hb,Nat.succ_mul]
        omega
      rw [Nat.min_eq_right hk]
    next =>
      rw [tile_ok _ _ _ hb,p2_eq',p2_eq',p2_eq', Nat.pow_mul (2^w) B (n/B+1),geom]
      rw [← Nat.pow_mul 2 w n,Nat.and_two_pow_sub_one_eq_mod]

private theorem simple_eq (N q : Nat) (L : List Term) :
    simple N q L = floors L N q := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    change e.w * (e.a*N/(e.b*q)) + simple N q L = _
    rw [ih, floors, floors, List.map_cons, List.sum_cons]


private theorem fire_eq {w : Nat} (hw : 0 < w) (n s a b : Nat) :
    fire w n s a b = hot sum8 w n s a b := by
  apply fire_eq_aux
  intro z d m hd
  rw [← Nat.pow_mul]
  have hq : 1 < 2^(w*d) := Nat.one_lt_two_pow (Nat.mul_pos hw hd).ne'
  apply geom_binary
  · rw [geom_eq hq]
    simp
  · intro i j
    rw [geom_eq hq, geom_eq hq, geom_eq hq, Finset.sum_range_add, Finset.mul_sum]
    simp only [Nat.pow_add]

private theorem fireFold_eq {w : Nat} (hw : 0 < w) (n s u v : Nat) (L : List Term) :
    fireFold w n s u v L = weights (2^w) n s u v L := by
  rw [← hotFold_eq]
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [fireFold, hotFold, fire_eq hw, ih]

def ready (P B : List Term) (r : Nat) : Bool :=
  Bands.exactRates P && Bands.exactRates B &&
    decide (Bands.rate P ≤ r) && decide (Bands.rate B ≤ r)

private theorem endpoints {P B : List Term} {r : Nat} (h : ready P B r = true)
    {N v a E w : Nat} (hc : r*N + (a+E)*v < 2^w*v) :
    floors P N v + a < 2^w ∧ floors B N v + E < 2^w := by
  have hv : 0 < v := by
    by_contra! hn
    rw [show v = 0 by omega, Nat.mul_zero, Nat.mul_zero] at hc
    omega
  simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hP,hB⟩,hp⟩,hb⟩ := h
  have h₁ := (Bands.bound (N:=N) hv hP).1.trans (Nat.mul_le_mul_right N hp)
  have h₂ := (Bands.bound (N:=N) hv hB).1.trans (Nat.mul_le_mul_right N hb)
  rw [Nat.add_mul, Nat.mul_comm a v, Nat.mul_comm E v, Nat.mul_comm (2^w) v] at hc
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=v)
    rw [Nat.mul_add]
    omega
  · apply Nat.lt_of_mul_lt_mul_left (a:=v)
    rw [Nat.mul_add]
    omega

noncomputable def window (light : Bool) (P B : List Term) (C : List Tail)
    (x y z d w u v s t : Nat) : Bool :=
  let n := t-s
  let Q := 2^(w+1)
  let H := 2^w
  let V := phases x y z
  let a := geom Q n
  let L := fireFold (w+1) n s u v P * a
  let R := (fireFold (w+1) n s u v B + charges Q n s u v C) * a
  let X := (fireFold (w+1) n s u v V + 2) * a
  let Y := jumpsFrom Q n s u v * a
  decide (0 < u) && decide (0 < v) &&
  (light || decide (simple (t*u) v P < H)) &&
  (light || decide (simple (t*u) v B + (C.map Tail.w).sum + d < H)) &&
  decide (floors V (t*u) v + 2 < H) && decide (t*u/v < H) &&
  masks w n L R d X Y

private theorem window_iff (light : Bool) (P B : List Term) (C : List Tail)
    (x y z d w u v s t : Nat)
    (h : light = true → floors P (t*u) v < 2^w ∧
      floors B (t*u) v + (C.map Tail.w).sum + d < 2^w) :
    window light P B C x y z d w u v s t = Packed.window P B C x y z d w u v s t := by
  simp only [window, Packed.window, fireFold_eq (Nat.succ_pos w), simple_eq]
  cases light with
  | false => simp only [Bool.false_or]
  | true =>
    obtain ⟨hP,hB⟩ := h rfl
    simp only [Bool.true_or, decide_eq_true hP, decide_eq_true hB]

theorem window_eq (P B : List Term) (C : List Tail)
    (x y z d w u v s t : Nat) :
    window false P B C x y z d w u v s t = Packed.window P B C x y z d w u v s t :=
  window_iff false P B C x y z d w u v s t (by simp)

theorem window_cached {P B : List Term} {r : Nat} (h : ready P B r = true)
    (C : List Tail) (x y z d w u v s t : Nat) :
    window (decide (r*(t*u) + ((C.map Tail.w).sum+d)*v < 2^w*v)) P B C x y z d w u v s t =
      Packed.window P B C x y z d w u v s t := by
  apply window_iff
  intro hs
  have ha := endpoints (a:=0) (E:=(C.map Tail.w).sum+d) (N:=t*u) (v:=v) (w:=w) h
    (by rw [Nat.zero_add]; exact of_decide_eq_true hs)
  rwa [Nat.add_zero, ← Nat.add_assoc] at ha

noncomputable def band (light : Bool) (P B : List Term) (C : List Tail) (a w u s t : Nat) : Bool :=
  let n := t-s
  let Q := 2^(w+1)
  let H := 2^w
  let g := geom Q n
  let L := (fireFold (w+1) n (s+1) u 1 P + a) * g
  let R := (fireFold (w+1) n s u 1 B + charges Q n s u 1 C) * g
  decide (0 < u) && (light || decide (simple (t*u) 1 P + a < H)) &&
    (light || decide (simple (t*u) 1 B + (C.map Tail.w).sum < H)) &&
    masks w n L R 0 0 0

private theorem band_iff (light : Bool) (P B : List Term) (C : List Tail) (a w u s t : Nat)
    (h : light = true → floors P (t*u) 1 + a < 2^w ∧
      floors B (t*u) 1 + (C.map Tail.w).sum < 2^w) :
    band light P B C a w u s t = Bands.check P B C a w u s t := by
  simp only [band, Bands.check, fireFold_eq (Nat.succ_pos w), simple_eq]
  cases light with
  | false => simp only [Bool.false_or]
  | true =>
    obtain ⟨hP,hB⟩ := h rfl
    simp only [Bool.true_or, decide_eq_true hP, decide_eq_true hB]

theorem band_eq (P B : List Term) (C : List Tail) (a w u s t : Nat) :
    band false P B C a w u s t = Bands.check P B C a w u s t :=
  band_iff false P B C a w u s t (by simp)

theorem band_cached {P B : List Term} {r : Nat} (h : ready P B r = true)
    (C : List Tail) (a w u s t : Nat) :
    band (decide (r*(t*u) + (a+(C.map Tail.w).sum) < 2^w)) P B C a w u s t =
      Bands.check P B C a w u s t := by
  apply band_iff
  intro hs
  exact endpoints h (by rw [Nat.mul_one,Nat.mul_one]; exact of_decide_eq_true hs)

end Erdos699.Seven.Analytic.Fast2
