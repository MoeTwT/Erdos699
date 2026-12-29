module

public import Erdos699.EightGeoSignedGenusCut
import all Erdos699.EightGeoSignedGenusCut
import all Erdos699.EightGenusPrice
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Joint integer cuts on the orders and their support

Write y for the indicator of a positive order x. Each coefficient of y
may have either sign. We minimize a*x + b*y + g*x*(x−1) over the
nonnegative integers by testing zero and a minimum on the positive integers.
Thus one proof may split on linear forms in the orders or on the number
of active positions in an arbitrary subset.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Cut.Active
open Price
set_option Elab.async false
set_option maxHeartbeats 2100000

def bit (x : ℕ) : ℕ := if 0 < x then 1 else 0
def flags (x : List ℕ) := x.map bit

def fee (g : ℕ) (a b : ℤ) : ℤ :=
  min 0 (b + if 0 ≤ a then a else vertex g a * (a+(g:ℤ)*(vertex g a-1)))

def bill (g : ℕ) : ℕ → Row → Row → ℤ
  | 0,_,_ => 0
  | n+1,q,r => fee g (q.headD 0) (r.headD 0) + bill g n q.tail r.tail

theorem fee_bound {g : ℕ} (hg : 0 < g) (a b : ℤ) (x : ℕ) :
    fee g a b ≤ a*x + b*bit x + (g:ℤ)*((x*(x-1):ℕ):ℤ) := by
  by_cases hx : 0 < x
  · rw [bit,ite_eq_left hx,Nat.cast_one,mul_one,add_comm (a*x),add_assoc]
    apply (min_le_right _ _).trans
    refine add_le_add_right ?_ _
    split
    next ha =>
      have h : a ≤ a*x := le_mul_of_one_le_right ha (by omega)
      exact h.trans (le_add_of_nonneg_right (mul_nonneg (by omega) (by omega)))
    next => exact Price.vertex_min hg a x
  rw [show x = 0 by omega]
  simpa only [bit,lt_self_iff_false,↓reduceIte,Nat.cast_zero,mul_zero,Nat.zero_mul,add_zero]
    using (show fee g a b ≤ 0 from min_le_left _ _)

private theorem dot_cons (x : List ℕ) (m : ℕ) (q : Row) :
    dot (m::x) q = q.headD 0 * m + dot x q.tail := by
  cases q with
  | nil => cases x <;> simp [dot]
  | cons => rfl

theorem bill_bound {g : ℕ} (hg : 0 < g) (x : List ℕ) (q r : Row) :
    bill g x.length q r ≤ dot x q + dot (flags x) r + (g:ℤ)*energy x := by
  induction x generalizing q r with
  | nil => cases q <;> cases r <;> simp [bill,flags,energy,dot]
  | cons a x ih =>
    have hb := add_le_add (fee_bound hg (q.headD 0) (r.headD 0) a) (ih q.tail r.tail)
    rw [List.length_cons,bill,show flags (a::x) = bit a :: flags x by rfl,dot_cons,dot_cons,
      show energy (a::x) = a*(a-1)+energy x by rfl,Nat.cast_add,mul_add]
    exact hb.trans_eq (by ring)

structure Cert where
  g : ℕ
  eqs : List ℤ
  cuts : List (ℕ × ℕ)
  marks : List (ℕ × ℕ)

def valid (n G : ℕ) (e c s : List Row) (w : Cert) :=
  let q := add (total e w.eqs) (sub c w.cuts)
  let r := sub s w.marks
  decide (0 < w.g ∧ (w.g:ℤ)*G < q.headD 0 + r.headD 0 + bill w.g n q.tail r.tail)

def rev (r : Row) := add [-1] (mul (-1) r)

inductive Tree
  | done (w : Cert)
  | split (active : Bool) (r : Row) (l h : Tree)

def check (n G : ℕ) (e c s : List Row) : Tree → Bool
  | .done w => valid n G e c s w
  | .split a r p q => if a then
      check n G e c (r::s) p && check n G e c (rev r::s) q
    else
      check n G e (r::c) s p && check n G e (rev r::c) s q

variable {x : List ℕ} {n G : ℕ} {e c s : List Row}

theorem invalid (hn : x.length = n) (hg : energy x ≤ G)
    (he : Zeros x e) (hc : Holds x c) (hs : Holds (flags x) s) {w : Cert}
    (h : valid n G e c s w = true) : False := by
  let q := add (total e w.eqs) (sub c w.cuts)
  let r := sub s w.marks
  change decide (0 < w.g ∧ (w.g:ℤ)*G < q.headD 0 + r.headD 0 + bill w.g n q.tail r.tail) = true at h
  obtain ⟨hp,ht⟩ := of_decide_eq_true h
  have hq : dot (1::x) q ≤ 0 := by
    unfold q
    rw [dot_add,Price.dot_total he,zero_add]
    exact Price.dot_sub hc _
  have hr : dot (1::flags x) r ≤ 0 := Price.dot_sub hs _
  have hu := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hg) (show 0 ≤ (w.g:ℤ) by omega)
  have hb := bill_bound hp x q.tail r.tail
  rw [hn] at hb
  rw [dot_cons,Nat.cast_one,mul_one] at hq hr
  omega

private theorem alt (x : List ℕ) (r : Row) :
    0 ≤ dot (1::x) r ∨ 0 ≤ dot (1::x) (rev r) := by
  have he : dot (1::x) [-1] = -1 := by cases x <;> simp [dot]
  rw [rev,dot_add,dot_mul,he]
  omega

theorem reject (hn : x.length = n) (hg : energy x ≤ G)
    (he : Zeros x e) (hc : Holds x c) (hs : Holds (flags x) s) {w : Tree}
    (h : check n G e c s w = true) : False := by
  induction w generalizing c s with
  | done w => exact invalid hn hg he hc hs h
  | split a r p q ihp ihq =>
    cases a <;> simp only [check,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at h
    · rcases alt x r with hr|hr
      · exact ihp (Price.extend hc hr) hs h.1
      · exact ihq (Price.extend hc hr) hs h.2
    · rcases alt (flags x) r with hr|hr
      · exact ihp hc (Price.extend hs hr) h.1
      · exact ihq hc (Price.extend hs hr) h.2

end Erdos699.Peaks.Eight.Quint.Geo.Cut.Active
