module

public import Erdos699.SevenFloorFast4
import all Erdos699.SevenFloorFast4
import all Erdos699.SevenFloorFast3
import all Erdos699.SevenFloorPackedSound
import all Erdos699.SevenFloorMask

/-!
# Packed fixed-point evaluation of rational floors

For R ≥ n*b, rounding both the slope a/b and offset c/b up to the
next multiple of 1/R preserves the floor at each index below n.
One packed affine expression computes every scaled sample. A mask
then removes the fractional part of each sample. When a size bound
fails the jump representation gives the same sequence.
-/

@[expose] public section
namespace Erdos699.Seven.Analytic.Fast5
open Packed Series Sweep Fast Fast4

set_option maxHeartbeats 2200000

def ramp (Q n : Nat) := Nat.div (Nat.sub (Nat.mul n (Nat.pow Q n)) (Nat.mul Q (geom Q n))) (Nat.sub Q 1)

def affine (w n s a b : Nat) : Nat :=
  let Q := p2 w 1
  let G := geom Q n
  let k := Nat.sub w 12
  let R := p2 k 1
  let F := Nat.mul (Nat.sub (Nat.div Q R) 1) G
  let J := ramp Q n
  let v := Nat.mul a s
  let h := Nat.div v b
  let c := Nat.mod v b
  let A := Nat.div (Nat.add (Nat.mul a R) (Nat.sub b 1)) b
  let C := Nat.div (Nat.add (Nat.mul c R) (Nat.sub b 1)) b
  if Nat.ble (Nat.mul n b) R && Nat.blt (Nat.add (Nat.mul A (Nat.sub n 1)) C) Q then
    Nat.add (Nat.mul h G) (Nat.land (Nat.shiftRight (Nat.add (Nat.mul A J) (Nat.mul C G)) k) F)
  else Nat.mul (jump w n s a b) G

def affFold (w n s u v : Nat) : List Term → Nat
  | [] => 0
  | e :: l => Nat.add (Nat.mul e.w (affine w n s (Nat.mul e.a u) (Nat.mul e.b v))) (affFold w n s u v l)

private theorem approx {x b : ℕ} (hb : 0 < b) :
    x ≤ (x+(b-1))/b*b ∧ (x+(b-1))/b*b < x+b := by
  have lo := Nat.div_mul_le_self (x+(b-1)) b
  have hi := Nat.lt_mul_div_succ (x+(b-1)) hb
  rw [Nat.mul_comm, Nat.succ_mul] at hi
  omega

private theorem round_eq {a c b n R i : ℕ} (hR : 0 < R) (hB : n*b ≤ R) (hi : i < n) :
    (((a*R + (b-1))/b)*i + (c*R+(b-1))/b)/R = (a*i+c)/b := by
  by_cases hb : b = 0
  · simp [hb]
  have hb' := Nat.pos_of_ne_zero hb
  let A := (a*R+(b-1))/b
  let C := (c*R+(b-1))/b
  let x := a*i+c
  have ha : a*R ≤ A*b ∧ A*b < a*R+b := approx hb'
  have hc : c*R ≤ C*b ∧ C*b < c*R+b := approx hb'
  have h1 : x*R ≤ (A*i+C)*b := by
    unfold x
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_right_comm a i R, Nat.mul_right_comm A i b]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ha.1) hc.1
  have h2 : (A*i+C)*b < (x+1)*R := by
    calc
      (A*i+C)*b = A*b*i+C*b := by ring
      _ < (a*R+b)*i+(c*R+b) := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ ha.2.le) hc.2
      _ = x*R+(i+1)*b := by unfold x; ring
      _ ≤ x*R+R := Nat.add_le_add_left ((Nat.mul_le_mul_right b hi).trans hB) _
      _ = (x+1)*R := (Nat.succ_mul _ _).symm
  change (A*i+C)/R = x/b
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hR]
    apply Nat.lt_of_mul_lt_mul_right (a:=b)
    rw [Nat.mul_right_comm (x/b+1) R b]
    exact h2.trans_le (Nat.mul_le_mul_right R (by rw [Nat.mul_comm (x/b+1)]; exact Nat.lt_mul_div_succ x hb'))
  · rw [Nat.le_div_iff_mul_le hR]
    apply Nat.le_of_mul_le_mul_right _ hb'
    rw [Nat.mul_right_comm (x/b) R b]
    exact (Nat.mul_le_mul_right R (Nat.div_mul_le_self _ _)).trans h1

private theorem ramp_eq {Q : ℕ} (hQ : 1 < Q) (n : ℕ) : ramp Q n = encode Q n id := by
  have hp : 0 < Q-1 := by omega
  have ht : encode Q n id * (Q-1) + Q * geom Q n = n * Q^n := by
    rw [geom_eq hQ, encode]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_mul, Nat.mul_add,
        add_right_comm, ← add_assoc, ih]
      simp only [id_eq, Nat.pow_succ]
      have he : Q-1+1 = Q := by omega
      rw [add_right_comm, Nat.add_comm (n*Q^n), ← Nat.mul_succ, Nat.succ_eq_add_one, he,
        Nat.add_mul n 1, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm Q (Q^n)]
  change (n * Q^n - Q * geom Q n)/(Q-1) = _
  rw [← ht, Nat.add_sub_cancel, Nat.mul_div_cancel _ hp]

private theorem extract {w k n : ℕ} (hk : k ≤ w) {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2^w) :
    (encode (2^w) n f >>> k) &&& ((2^(w-k)-1) * geom (2^w) n) =
      encode (2^w) n (fun i => f i / 2^k) := by
  by_cases hw : w = 0
  · subst w
    have hr : encode (2^0) n (fun i => f i / 2^k) = encode (2^0) n (fun _ => 0) := by
      apply enc_congr
      intro i hi
      have hi' := hf i hi
      simp only [pow_zero] at hi'
      rw [show f i = 0 by omega, Nat.zero_div]
    rw [hr]
    simp [encode]
  have hQ : 1 < 2^w := Nat.one_lt_two_pow hw
  rw [enc_const hQ]
  have hD : 2^(w-k) ≤ 2^w := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hMask : 2^(w-k)-1 < 2^w := by omega
  induction n generalizing f with
  | zero => simp [encode]
  | succ n ih =>
    have h0 := hf 0 (Nat.succ_pos _)
    have hz : f 0 / 2^k < 2^(w-k) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hk]
      exact h0
    have h := ih (f:=fun i => f (i+1)) (fun i hi => hf (i+1) (by omega))
    apply Nat.eq_of_testBit_eq
    intro j
    rw [enc_succ, enc_succ, enc_succ, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_mul_add _ h0, Nat.testBit_two_pow_mul_add _ hMask,
      Nat.testBit_two_pow_mul_add _ (hz.trans_le hD)]
    by_cases hj : j < w
    · rw [ite_eq_left hj, ite_eq_left hj, Nat.testBit_two_pow_sub_one]
      by_cases hs : j < w-k
      · rw [decide_eq_true hs, Bool.and_true, ite_eq_left (by omega), ← Nat.shiftRight_eq_div_pow,
          Nat.testBit_shiftRight]
      · rw [decide_eq_false hs, Bool.and_false]
        exact (Nat.testBit_lt_two_pow (hz.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm
    · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right (by omega),
        show k+j-w = k+(j-w) by omega]
      have hh := congrArg (fun x : ℕ => x.testBit (j-w)) h
      simpa only [Nat.testBit_and, Nat.testBit_shiftRight] using hh

private theorem p2one (w : ℕ) : p2 w 1 = 2^w := by
  change 1 <<< (w*1) = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mul_one]

private theorem affine_eq {w : ℕ} (hQ : 1 < 2^w) (n s a b : ℕ) :
    affine w n s a b ≡ encode (2^w) n (fun i => a*(s+i)/b) [MOD (2^w)^n] := by
  let k := w-12
  let R := 2^k
  let A := (a*R+(b-1))/b
  let c := a*s%b
  let C := (c*R+(b-1))/b
  have hk : k ≤ w := Nat.sub_le _ _
  simp only [affine, p2one, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
  split
  next h =>
    have hB : n*b ≤ R := h.1
    have hA : A*(n-1)+C < 2^w := h.2
    change a*s/b * geom (2^w) n +
       (((A * ramp (2^w) n + C * geom (2^w) n) >>> k) &&&
       ((2^w / 2^k - 1) * geom (2^w) n)) ≡ _ [MOD _]
    rw [Nat.pow_div hk (by decide), ramp_eq hQ, enc_mul, enc_const hQ n C, enc_add]
    have hq (i : ℕ) (hi : i < n) : A * id i + C < 2^w :=
      (Nat.add_le_add_right (Nat.mul_le_mul_left A (show i ≤ n-1 by omega)) C).trans_lt hA
    rw [extract hk hq, enc_const hQ, enc_add]
    unfold Nat.ModEq
    apply congrArg (· % (2^w)^n)
    apply enc_congr
    intro i hi
    change a*s/b + (A*i+C)/R = a*(s+i)/b
    have he : (A*i+C)/R = (a*i+c)/b := round_eq (Nat.two_pow_pos _) hB hi
    rw [he]
    by_cases hb : b = 0
    · simp [hb]
    rw [Nat.mul_add a, show a*s+a*i = b*(a*s/b)+(a*i+c) by
      have := Nat.mod_add_div (a*s) b
      unfold c
      omega, Nat.mul_add_div (Nat.pos_of_ne_zero hb)]
  next => exact Fast4.jump_eq hQ n s a b

private theorem affFold_eq {w : ℕ} (hQ : 1 < 2^w) (n s u v : ℕ) (L : List Term) :
    affFold w n s u v L ≡ encode (2^w) n (fun i => floors L ((s+i)*u) v) [MOD (2^w)^n] := by
  induction L with
  | nil => simp [affFold, encode, floors, Nat.ModEq]
  | cons e L ih =>
    let Q := 2^w
    change (e.w * affine w n s (e.a*u) (e.b*v) + affFold w n s u v L) ≡
      encode Q n (fun i => e.w*(e.a*((s+i)*u)/(e.b*v)) + floors L ((s+i)*u) v) [MOD Q^n]
    rw [← enc_add, ← enc_mul]
    simp only [show ∀ i, e.a * ((s+i)*u) = e.a*u*(s+i) by intro i; ac_rfl]
    exact ((affine_eq hQ n s _ _).mul_left _).add ih

noncomputable def band (P B : List Term) (C : List Tail) (a w u s t r m : ℕ) : Bool :=
  let n := t-s
  let Q := 2^(w+1)
  let g := geom Q n
  let L := affFold (w+1) n (s+1) u 1 P + a * g
  let R := affFold (w+1) n s u 1 B + charges Q n s u 1 C * g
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
  have hc : a * geom (2^(w+1)) n ≡ encode (2^(w+1)) n (fun _ => a) [MOD (2^(w+1))^n] := by
    rw [enc_const hQ]
  have hL := (affFold_eq hQ n (s+1) u 1 P).add hc
  rw [enc_add] at hL
  have hR := (affFold_eq hQ n s u 1 B).add (charges_eq hQ hu n s 1 C)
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

end Erdos699.Seven.Analytic.Fast5
