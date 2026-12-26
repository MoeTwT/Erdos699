module

public import Erdos699.EightEarly37
public import Erdos699.EightEarlySharper

/-!
# Weighted bounds from two-dimensional interval splits

The coordinates b and d are the levels of 3 and 7. Each truncated row
controls either the level at 2 or the level at 5, together with b and d.
If the lower endpoints already force the first coordinate below its
truncation, the row also bounds the untruncated three-term sum up to
the two excesses at the upper endpoints.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Grid
open Nine

set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1000000000

structure Cut where
  x : ℕ
  b : ℕ
  d : ℕ
  k : ℕ

def Cut.holds (r : Cut) (x b d : ℕ) : Prop :=
  min x r.x + min b r.b + min d r.d < r.k

def Valid (R : List Cut) (x b d : ℕ) := ∀ r ∈ R, r.holds x b d

def empty : Cut := ⟨0,0,0,4000000⟩

def fetch (R : List Cut) (i : ℕ) := R[i]?.getD empty

theorem valid_fetch {R : List Cut} {x b d : ℕ} (h : Valid R x b d) (i : ℕ) :
    (fetch R i).holds x b d := by
  unfold fetch
  cases hi : R[i]? with
  | some r => exact h r (List.mem_of_getElem? hi)
  | none => simp [empty, Cut.holds]

structure Box where
  l : ℕ
  r : ℕ
  u : ℕ
  v : ℕ

def Box.inside (B : Box) (b d : ℕ) := B.l ≤ b ∧ B.r ≤ d ∧ b ≤ B.u ∧ d ≤ B.v

def Cut.room (R : Cut) (B : Box) :=
  R.k - 1 - min B.l R.b - min B.r R.d

def Cut.cap (R : Cut) (B : Box) :=
  if R.room B < R.x then R.room B else 1000000

def Cut.total (R : Cut) (B : Box) :=
  if R.room B < R.x then R.k-1+(B.u-R.b)+(B.v-R.d) else 3000000

def Cut.pair (R : Cut) (B : Box) := R.k-1+(B.u-R.b)+(B.v-R.d)

theorem Cut.limits {R : Cut} {x b d : ℕ} {B : Box} (hr : R.holds x b d)
    (hi : B.inside b d) (hx : x ≤ 1000000) (hb : b ≤ 1000000) (hd : d ≤ 1000000) :
    x ≤ R.cap B ∧ x+b+d ≤ R.total B := by
  obtain ⟨hl,hm,hu,hv⟩ := hi
  unfold Cut.holds at hr
  have h : min x R.x ≤ R.room B := by
    unfold room
    have h1 := min_le_min_right R.b hl
    have h2 := min_le_min_right R.d hm
    omega
  unfold cap total
  split
  · have hx' : min x R.x = x := by omega
    rw [hx'] at hr h
    exact ⟨h,by omega⟩
  · exact ⟨hx, by omega⟩

theorem Cut.pair_bound {R : Cut} {b d : ℕ} {B : Box} (hr : R.holds 0 b d)
    (hi : B.inside b d) :
    min B.l R.b + min B.r R.d < R.k ∧ b+d ≤ R.pair B := by
  obtain ⟨hl,hm,hu,hv⟩ := hi
  unfold Cut.holds at hr
  unfold pair
  have h1 := min_le_min_right R.b hl
  have h2 := min_le_min_right R.d hm
  omega

def success (B : Box) (ax atot cx ctot h : Cut) : Bool :=
  let H := min 1878018 (min (B.u+B.v) (h.pair B))
  let TA := min 2425000 (min (H+ax.cap B) (atot.total B))
  let TC := min 2372000 (min (H+cx.cap B) (ctot.total B))
  let S := min 2928084 (min (TA+cx.cap B) (TC+ax.cap B))
  decide (h.k ≤ min B.l h.b + min B.r h.d ∨ 5*S+4*max TA TC+H ≤ 25330000)

def Result (w : Quad) : Prop :=
  9*w.a + 10*w.b + 5*w.c + 10*w.d ≤ 25330000 ∧
  5*w.a + 10*w.b + 9*w.c + 10*w.d ≤ 25330000

structure Limits (w : Quad) : Prop where
  point : w.LE ⟨1000000,1000000,1000000,1000000⟩
  h : w.b+w.d ≤ 1878018
  a : w.a+w.b+w.d ≤ 2425000
  c : w.c+w.b+w.d ≤ 2372000
  s : w.sum ≤ 2928084

private theorem leaf {w : Quad} {B : Box} {ax atot cx ctot h : Cut}
    (hw : Limits w) (hi : B.inside w.b w.d)
    (ha : ax.holds w.a w.b w.d) (hta : atot.holds w.a w.b w.d)
    (hc : cx.holds w.c w.b w.d) (htc : ctot.holds w.c w.b w.d)
    (hh : h.holds 0 w.b w.d) (hv : success B ax atot cx ctot h = true) :
    Result w := by
  obtain ⟨⟨ma,mb,mc,md⟩,mh,mta,mtc,ms⟩ := hw
  have ha' := (Cut.limits ha hi ma mb md).1
  have hta' := (Cut.limits hta hi ma mb md).2
  have hc' := (Cut.limits hc hi mc mb md).1
  have htc' := (Cut.limits htc hi mc mb md).2
  obtain ⟨hk,hbd⟩ := Cut.pair_bound hh hi
  simp only [success, decide_eq_true_eq] at hv
  have hv' := hv.resolve_left (not_le_of_gt hk)
  let H := min 1878018 (min (B.u+B.v) (h.pair B))
  let TA := min 2425000 (min (H+ax.cap B) (atot.total B))
  let TC := min 2372000 (min (H+cx.cap B) (ctot.total B))
  let S := min 2928084 (min (TA+cx.cap B) (TC+ax.cap B))
  have hu : w.b+w.d ≤ H :=
    le_min mh (le_min (Nat.add_le_add hi.2.2.1 hi.2.2.2) hbd)
  have hua : w.a+w.b+w.d ≤ TA := le_min mta (le_min (by omega) hta')
  have huc : w.c+w.b+w.d ≤ TC := le_min mtc (le_min (by omega) htc')
  have hus : w.sum ≤ S := le_min ms (le_min (by unfold Quad.sum; omega) (by unfold Quad.sum; omega))
  have hsum : 5*S+4*max TA TC+H ≤ 25330000 := hv'
  have h1 := hua.trans (le_max_left TA TC)
  have h2 := huc.trans (le_max_right TA TC)
  clear * - hu hus hsum h1 h2
  unfold Result
  unfold Quad.sum at hus
  omega

inductive Proof where
  | tip (a t c s h : ℕ)
  | left (k : ℕ) (p q : Proof)
  | right (k : ℕ) (p q : Proof)

def check (A C H : List Cut) : Proof → Box → Bool
  | .tip a t c s h, B =>
    success B (fetch A a) (fetch A t) (fetch C c) (fetch C s) (fetch H h)
  | .left k p q, B => check A C H p {B with u := k} && check A C H q {B with l := k+1}
  | .right k p q, B => check A C H p {B with v := k} && check A C H q {B with r := k+1}

theorem sound {w : Quad} {A C H : List Cut} {e : Proof} {B : Box}
    (hw : Limits w) (ha : Valid A w.a w.b w.d) (hc : Valid C w.c w.b w.d)
    (hh : Valid H 0 w.b w.d) (hi : B.inside w.b w.d)
    (hv : check A C H e B = true) : Result w := by
  induction e generalizing B with
  | tip a t c s h =>
    exact leaf hw hi (valid_fetch ha a) (valid_fetch ha t) (valid_fetch hc c)
      (valid_fetch hc s) (valid_fetch hh h) hv
  | left k p q ihp ihq =>
    simp only [check, Bool.and_eq_true] at hv
    rcases le_or_gt w.b k with h|h
    · exact ihp (B:={B with u := k}) ⟨hi.1,hi.2.1,h,hi.2.2.2⟩ hv.1
    · exact ihq (B:={B with l := k+1}) ⟨h,hi.2⟩ hv.2
  | right k p q ihp ihq =>
    simp only [check, Bool.and_eq_true] at hv
    rcases le_or_gt w.d k with h|h
    · exact ihp (B:={B with v := k}) ⟨hi.1,hi.2.1,hi.2.2.1,h⟩ hv.1
    · exact ihq (B:={B with r := k+1}) ⟨hi.1,h,hi.2.2⟩ hv.2

end Erdos699.Peaks.Eight.Grid
