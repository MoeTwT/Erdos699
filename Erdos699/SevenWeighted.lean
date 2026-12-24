module

public import Erdos699.SlotPeak
import all Erdos699.SevenRamp

/-!
# Two weighted polynomials for the seventh column

The first product is tailored to peak positions {0,1,4} and the second
to {0,2,3}. Their row multiplicities are certified on the residue
triangle. The last conic in the second product is indefinite. Small
residues of the row show that its value cannot vanish.
-/

@[expose] public section
namespace Erdos699.Seven
open Peaks Peaks.Slots

def mA : ℕ → ℕ
  | 0 => 116
  | 1 => 104
  | 2 => 108
  | 3 => 87
  | 4 => 58
  | 5 => 58
  | 6 => 46
  | _ => 0

def mB : ℕ → ℕ
  | 0 => 24
  | 1 => 27
  | 2 => 16
  | 3 => 12
  | 4 => 10
  | 5 => 10
  | 6 => 8
  | _ => 0

namespace Weighted

private def residue (n : ℕ) : Prop :=
  n % 5 = 2 ∨ n % 5 = 3 ∨ n % 8 = 2 ∨ n % 4 = 3

private theorem mod_five : ∀ a b : ZMod 5, a+b=2 ∨ a+b=3 →
    (a+b)^2+9*(a+b) ≠ 10*a*b+10 := by decide +kernel

private theorem mod_eight : ∀ a b : ZMod 8, a+b=2 ∨ a+b=3 ∨ a+b=7 →
    (a+b)^2+9*(a+b) ≠ 10*a*b+10 := by decide +kernel

private theorem no_zero {x y : ℕ} (hr : residue (x+y)) :
    (x+y)^2 + 9*(x+y) ≠ 10*x*y+10 := by
  intro he
  unfold residue at hr
  rcases (show (x+y)%5=2 ∨ (x+y)%5=3 ∨ ((x+y)%8=2 ∨ (x+y)%8=3 ∨ (x+y)%8=7)
      by omega) with h|h|h
  · apply mod_five x y (Or.inl ?_)
    · exact_mod_cast congrArg (fun a : ℕ => (a : ZMod 5)) he
    rw [← Nat.cast_add, ← ZMod.natCast_mod (x+y) 5, h]
    norm_num
  · apply mod_five x y (Or.inr ?_)
    · exact_mod_cast congrArg (fun a : ℕ => (a : ZMod 5)) he
    rw [← Nat.cast_add, ← ZMod.natCast_mod (x+y) 5, h]
    norm_num
  · apply mod_eight x y ?_
    · exact_mod_cast congrArg (fun a : ℕ => (a : ZMod 8)) he
    rw [← Nat.cast_add, ← ZMod.natCast_mod (x+y) 8]
    rcases h with h|h|h <;> rw [h] <;> decide

private inductive Curve
  | line (k : Fin 4)
  | a | b | c | d | e | f | z
  deriving DecidableEq

open Curve

private def left : Curve → ℕ → ℕ → ℕ
  | line _, x, _ => x
  | a, x, y => x^2 + y^2 + 6
  | b, x, y => x^2 + 3*y^2 + 6
  | c, x, y => x^2 + x*y + y^2 + 6
  | d, x, y => 2*x^2 + x*y + 2*y^2 + 12
  | e, x, y => 2*x^2 + 3*y^2 + 6
  | f, x, y => 3*x^2 + 3*y^2
  | z, x, y => (x+y)^2 + 9*(x+y)

private def right : Curve → ℕ → ℕ → ℕ
  | line k, _, _ => k
  | a, x, y => 5*x + 3*y
  | b, x, y => 5*x + 9*y
  | c, x, y => 5*x + 5*y
  | d, x, y => 10*x + 10*y
  | e, x, y => 8*x + 9*y
  | f, x, y => 4*x*y + 3*x + 3*y
  | z, x, y => 10*x*y + 10

private def deg : Curve → ℕ
  | line _ => 1
  | _ => 2

private def loss : Curve → ℕ
  | line _ => 0
  | _ => 2

private theorem left_congr {s t x y q : ℕ} (hs : s ≡ x [MOD q]) (ht : t ≡ y [MOD q])
    (u : Curve) : left u s t ≡ left u x y [MOD q] := by
  cases u <;> simp only [left] <;>
    repeat' first | exact hs | exact ht | rfl | apply Nat.ModEq.add | apply Nat.ModEq.mul

private theorem right_congr {s t x y q : ℕ} (hs : s ≡ x [MOD q]) (ht : t ≡ y [MOD q])
    (u : Curve) : right u s t ≡ right u x y [MOD q] := by
  cases u <;> simp only [right] <;>
    repeat' first | exact hs | exact ht | rfl | apply Nat.ModEq.add | apply Nat.ModEq.mul

private theorem nonzero {x y : ℕ} (hx : 7 < x) (hy : 7 < y) (u : Curve)
    (hr : u = z → residue (x+y)) : left u x y ≠ right u x y := by
  cases u with
  | line k => simp only [left,right]; omega
  | z => exact no_zero (hr rfl)
  | _ =>
    simp only [left,right]
    nlinarith [two_mul_le_add_sq x y, Nat.mul_le_mul_left x hx, Nat.mul_le_mul_left y hy]

set_option maxHeartbeats 600000 in
private theorem bound {x y : ℕ} (hx : 7 < x) (hy : 7 < y) (u : Curve) :
    Nat.dist (left u x y) (right u x y) ≤ 2^loss u * (x+y)^deg u := by
  cases u with
  | line k => simp only [left,right,Nat.dist,deg,loss,pow_zero,pow_one,one_mul]; omega
  | _ =>
    have aux (u v w : ℕ) (hu : u ≤ w) (hv : v ≤ w) : Nat.dist u v ≤ w := by
      unfold Nat.dist
      omega
    simp only [left,right,loss,deg]
    apply aux <;> nlinarith [Nat.mul_le_mul_left x hx, Nat.mul_le_mul_left y hy]

private structure Piece where
  curve : Curve
  swap : Bool
  power : ℕ

private def Piece.val (w : Piece) (x y : ℕ) : ℕ :=
  let s := if w.swap then y else x
  let t := if w.swap then x else y
  Nat.dist (left w.curve s t) (right w.curve s t)

private def F (L : List Piece) (x y : ℕ) : ℕ :=
  (L.map (fun w => w.val x y ^ w.power)).prod

private def D (L : List Piece) : ℕ := (L.map (fun w => deg w.curve * w.power)).sum
private def C (L : List Piece) : ℕ := (L.map (fun w => loss w.curve * w.power)).sum
private def score (L : List Piece) (s t : ℕ) : ℕ :=
  (L.map (fun w => if w.val s t = 0 then w.power else 0)).sum

private theorem val_bound {x y : ℕ} (hx : 7 < x) (hy : 7 < y) (w : Piece)
    (hr : w.curve = z → residue (x+y)) :
    0 < w.val x y ∧ w.val x y ≤ 2^loss w.curve * (x+y)^deg w.curve := by
  unfold Piece.val
  cases w.swap
  · exact ⟨Nat.dist_pos_of_ne (nonzero hx hy _ hr), bound hx hy _⟩
  · rw [Nat.add_comm x y] at hr ⊢
    exact ⟨Nat.dist_pos_of_ne (nonzero hy hx _ hr), bound hy hx _⟩

private theorem size {x y : ℕ} (hx : 7 < x) (hy : 7 < y) (L : List Piece)
    (hr : ∀ w ∈ L, w.curve = z → residue (x+y)) :
    0 < F L x y ∧ F L x y ≤ 2^C L * (x+y)^D L := by
  induction L with
  | nil => simp [F,C,D]
  | cons w L ih =>
    obtain ⟨hp,hu⟩ := val_bound hx hy w (hr _ (by simp))
    obtain ⟨ht,hv⟩ := ih (fun v h => hr v (List.mem_cons_of_mem _ h))
    simp only [F,C,D,List.map_cons,List.prod_cons,List.sum_cons] at *
    refine ⟨Nat.mul_pos (pow_pos hp _) ht, ?_⟩
    rw [pow_add, pow_add, pow_mul, pow_mul, mul_mul_mul_comm, ← mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hu _) hv

private theorem vanishes {s t x y q : ℕ} (hs : s ≡ x [MOD q]) (ht : t ≡ y [MOD q])
    (u : Curve) (he : Nat.dist (left u s t) (right u s t) = 0) :
    q ∣ Nat.dist (left u x y) (right u x y) := by
  have hv := left_congr hs ht u
  rw [Nat.eq_of_dist_eq_zero he] at hv
  have hh := hv.symm.trans (right_congr hs ht u)
  exact dvd_add hh.symm.dvd' hh.dvd'

private theorem divides {s t x y q : ℕ} (hs : s ≡ x [MOD q]) (ht : t ≡ y [MOD q])
    (L : List Piece) : q ^ score L s t ∣ F L x y := by
  induction L with
  | nil => simp [F,score]
  | cons w L ih =>
    simp only [F,score,List.map_cons,List.prod_cons,List.sum_cons] at *
    rw [pow_add]
    refine mul_dvd_mul ?_ ih
    split
    · rename_i he
      apply pow_dvd_pow_of_dvd
      unfold Piece.val at he ⊢
      cases h : w.swap <;> rw [h] at he
      · exact vanishes hs ht w.curve he
      · exact vanishes ht hs w.curve he
    · simp


private def first : List Piece := [
  ⟨line 0,false,58⟩, ⟨line 0,true,58⟩, ⟨line 1,false,45⟩, ⟨line 1,true,45⟩,
  ⟨line 2,false,33⟩, ⟨line 2,true,33⟩, ⟨line 3,false,13⟩, ⟨line 3,true,13⟩,
  ⟨a,false,9⟩, ⟨a,true,9⟩, ⟨b,false,1⟩, ⟨b,true,1⟩, ⟨c,false,2⟩, ⟨d,false,4⟩]

private def second : List Piece := [
  ⟨line 0,false,10⟩, ⟨line 0,true,10⟩, ⟨line 1,false,8⟩, ⟨line 1,true,8⟩,
  ⟨line 2,false,5⟩, ⟨line 2,true,5⟩, ⟨e,false,2⟩, ⟨e,true,2⟩, ⟨f,false,4⟩, ⟨z,false,1⟩]

private def Covers (L : List Piece) (m : ℕ → ℕ) : Prop :=
  ∀ s t : Fin 7, s.val+t.val < 7 → m (s.val+t.val) ≤ score L s t

set_option maxHeartbeats 2000000 in
private theorem first_covers : Covers first mA := by
  unfold Covers
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem second_covers : Covers second mB := by
  unfold Covers
  decide +kernel

private theorem prime_bound {L : List Piece} {m : ℕ → ℕ}
    (hc : Covers L m) (hm : ∀ t : Fin 7, m t ≤ 128)
    {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 7 ≤ q ∧ q ∣ Nat.gcd (n.choose 7) (n.choose j))
    (hF : 0 < F L j (n-j)) (p t : ℕ) (hp : p.Prime) (hpi : 7 ≤ p)
    (ht : t < 7) (hd : top n 7 p ∣ n-t) :
    m t * depth n 7 p ≤ (F L j (n-j)).factorization p + (7^128 : ℕ).factorization p := by
  let k := depth n 7 p
  change m t * k ≤ _
  by_cases h0 : k = 0
  · simp [h0]
  have hkp : 0 < k := Nat.pos_of_ne_zero h0
  by_cases hq : 7 < p^k
  swap
  · have hl := Nat.le_self_pow hkp.ne' p
    have hp7 : p = 7 := by omega
    have hk1 : k ≤ 1 := (Nat.pow_le_pow_iff_right hp.one_lt).mp (by rw [pow_one]; omega)
    subst p
    rw [Nat.Prime.factorization_pow hp]
    exact (Nat.mul_le_mul (hm ⟨t,ht⟩) hk1).trans (by simp)
  apply le_trans _ (Nat.le_add_right _ _)
  have hr := Erdos699.Seven.residue (by omega : t ≤ n) (by omega : t < p^k) hd
  have hp1 : p ∣ n.choose 7 := E699B3.dvd_choose_of_digit hp (by omega) hkp
    (by rw [hr, Nat.mod_eq_of_lt hq]; exact ht)
  have hs : j % p^k ≤ t := by
    by_contra! h
    have hp2 := E699B3.dvd_choose_of_digit hp (by omega : j ≤ n) hkp (by omega)
    exact hbad ⟨p,hp,hpi,Nat.dvd_gcd hp1 hp2⟩
  have hs' : j%p^k + (n-j)%p^k = t := by
    have he := Nat.add_mod j (n-j) (p^k)
    rw [Nat.add_sub_of_le (by omega : j ≤ n), hr] at he
    by_cases h : j%p^k + (n-j)%p^k < p^k
    · rw [Nat.mod_eq_of_lt h] at he
      exact he.symm
    have hh := Nat.mod_lt (n-j) (by omega : 0 < p^k)
    rw [Nat.mod_eq_sub_mod (by omega : p^k ≤ j%p^k + (n-j)%p^k),
      Nat.mod_eq_of_lt (by omega : j%p^k + (n-j)%p^k - p^k < p^k)] at he
    omega
  have ht' : (n-j)%p^k < 7 := (Nat.le_add_left _ _).trans_lt (hs'.trans_lt ht)
  have hl : m (j%p^k + (n-j)%p^k) ≤ score L (j%p^k) ((n-j)%p^k) :=
    hc ⟨_,hs.trans_lt ht⟩ ⟨_,ht'⟩ (hs'.trans_lt ht)
  rw [hs'] at hl
  apply (hp.pow_dvd_iff_le_factorization hF.ne').mp
  rw [Nat.mul_comm, pow_mul]
  exact (pow_dvd_pow _ hl).trans (divides (Nat.mod_mod _ _) (Nat.mod_mod _ _) L)

private theorem witness {L : List Piece} {m : ℕ → ℕ} {D' : ℕ}
    (hc : Covers L m) (hm : ∀ t : Fin 7, m t ≤ 128) (hD : D L = D') (hC : C L ≤ 64)
    {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 7 ≤ q ∧ q ∣ Nat.gcd (n.choose 7) (n.choose j))
    (hr : ∀ w ∈ L, w.curve = z → residue n) :
    ∃ f : ℕ, 0 < f ∧ f ≤ 2^64 * n^D' ∧
      ∀ p t : ℕ, p.Prime → 7 ≤ p → t < 7 → top n 7 p ∣ n-t →
        m t * depth n 7 p ≤ f.factorization p + (7^128 : ℕ).factorization p := by
  have he : j+(n-j) = n := by omega
  obtain ⟨hp,hb⟩ := size hij (by omega : 7 < n-j) L (by rw [he]; exact hr)
  rw [he,hD] at hb
  exact ⟨_,hp,hb.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hC)),
    prime_bound hc hm hij hj hbad hp⟩

end Weighted

open Weighted

/-- The degree-350 product for the offsets 0, 1 and 4. -/
theorem polyA {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 7 ≤ q ∧ q ∣ Nat.gcd (n.choose 7) (n.choose j)) :
    ∃ F : ℕ, 0 < F ∧ F ≤ 2^64 * n^350 ∧
      ∀ p t : ℕ, p.Prime → 7 ≤ p → t < 7 → top n 7 p ∣ n-t →
        mA t * depth n 7 p ≤ F.factorization p + (7^128 : ℕ).factorization p := by
  apply Weighted.witness first_covers (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hij hj hbad
  intro w hw hz
  have h : ∀ u ∈ first, u.curve ≠ Curve.z := by decide +kernel
  exact (h _ hw hz).elim

/-- The degree-64 product for the offsets 0, 2 and 3. -/
theorem polyB {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 7 ≤ q ∧ q ∣ Nat.gcd (n.choose 7) (n.choose j))
    (hr : n % 5 = 2 ∨ n % 5 = 3 ∨ n % 8 = 2 ∨ n % 4 = 3) :
    ∃ F : ℕ, 0 < F ∧ F ≤ 2^64 * n^64 ∧
      ∀ p t : ℕ, p.Prime → 7 ≤ p → t < 7 → top n 7 p ∣ n-t →
        mB t * depth n 7 p ≤ F.factorization p + (7^128 : ℕ).factorization p :=
  Weighted.witness second_covers (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hij hj hbad (fun _ _ _ => hr)

end Erdos699.Seven
