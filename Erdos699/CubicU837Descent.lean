module

public import Erdos699.CubicU837Ring

/-!
# An integer trace certificate for discriminant 837

The trace differences for 1/(UV), U and V give coordinates on the
cone where multiplication by none of them decreases the height.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U837

def tr (r : T) : ℤ := 3*r.1+12*r.2.2
def height (q : T) : ℤ := tr (mul q q)

private def diff (w r : T) : ℤ := tr (mul (mul w w) r) - tr r

private theorem difference (w q : T) :
    diff w (mul q q) = height (mul w q) - height q := by
  unfold diff height
  rw [mul_assoc,mul_assoc,← mul_assoc q w q,mul_comm q w,mul_assoc]

set_option maxHeartbeats 1100000 in
private theorem cone (r : T)
    (ha : 0 ≤ diff (mul iu iv) r) (hb : 0 ≤ diff u r) (hc : 0 ≤ diff v r) :
    tr r ^ 3 ≤ 333^3 * norm r := by
  let a := diff (mul iu iv) r
  let b := diff u r
  let c := diff v r
  have ha' : 0 ≤ a := ha
  have hb' : 0 ≤ b := hb
  have hc' : 0 ≤ c := hc
  have hid : 806510668959772626456576 * (333^3 * norm r - tr r ^ 3) =
      789814076399104*a^3 + 66009519838397952*b^3 + 1773495440199873*c^3 +
      5868948952239782400*a^2*b + 763998644306868208128*a*b^2 +
      4782744033702552000*a^2*c + 7070361783900969096*a*c^2 +
      883819272015342521280*b^2*c + 8955819581966788392*b*c^2 + 34740615361103934521472*a*b*c := by
    simp [a,b,c,diff,u,v,iu,iv,mul,tr,norm]
    ring
  have hp : 0 ≤ 806510668959772626456576 * (333^3 * norm r - tr r ^ 3) := by
    rw [hid]
    positivity
  linarith only [hp]

private theorem bounded {q : T} (hn : norm q = 1)
    (ha : height q ≤ height (mul (mul iu iv) q))
    (hb : height q ≤ height (mul u q))
    (hc : height q ≤ height (mul v q)) :
    height q ≤ 333 := by
  have h (w : T) (hw : height q ≤ height (mul w q)) :
      0 ≤ diff w (mul q q) := by rw [difference]; omega
  have h1 : height q ^ 3 ≤ 333^3 * norm (mul q q) :=
    cone _ (h _ ha) (h _ hb) (h _ hc)
  rw [norm_mul,hn] at h1
  by_contra! hf
  have h2 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 334)
    (show (334:ℤ) ≤ height q by omega) 3
  omega

private theorem scale {q : T} :
    0 ≤ height q ∧ 10*q.1^2 ≤ 11*height q ∧ 11*q.2.1^2 ≤ height q ∧
      23*q.2.2^2 ≤ height q := by
  obtain ⟨x,y,z⟩ := q
  simp only [height,tr,mul]
  have hx := sq_nonneg (12*y-3*z)
  have hy := sq_nonneg (855*z+144*x)
  have hyy := sq_nonneg (3*x+12*z)
  have hz := sq_nonneg (24*z-3*y)
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [hx,hy,sq_nonneg x]
  · linarith only [hx,hy,sq_nonneg x]
  · linarith only [hyy,hz,sq_nonneg y]
  · linarith only [hyy,hx,sq_nonneg z]

theorem height_nonneg (q : T) : 0 ≤ height q := scale.1

private def terminal (x y z : ℤ) : Bool :=
  let q : T := (x,y,z)
  decide (norm q = 1 → height q ≤ height (mul (mul iu iv) q) →
    height q ≤ height (mul u q) → height q ≤ height (mul v q) →
    height q ≤ height (mul iu q) → q = one)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2300000 in
private theorem table :
    ((List.range 39).all fun i => (List.range 11).all fun j => (List.range 7).all fun k =>
      terminal ((i:ℤ)-19) ((j:ℤ)-5) ((k:ℤ)-3)) = true := by
  decide +kernel

/-- A strict height descent outside the identity. -/
theorem reduce_unit {q : T} (hn : norm q = 1) :
    q = one ∨ height (mul (mul iu iv) q) < height q ∨
      height (mul u q) < height q ∨ height (mul v q) < height q ∨
      height (mul iu q) < height q := by
  by_contra! h
  obtain ⟨hne,ha,hb,hc,hd⟩ := h
  have ht := bounded hn ha hb hc
  obtain ⟨x,y,z⟩ := q
  obtain ⟨-,hx,hy,hz⟩ := scale (q := (x,y,z))
  change 10*x^2 ≤ _ at hx
  change 11*y^2 ≤ _ at hy
  change 23*z^2 ≤ _ at hz
  have hxx : -19 ≤ x ∧ x ≤ 19 := by
    constructor <;> by_contra! h
    · nlinarith only [hx,ht,show x ≤ -20 by omega]
    · nlinarith only [hx,ht,show 20 ≤ x by omega]
  have hyy : -5 ≤ y ∧ y ≤ 5 := by
    constructor <;> by_contra! h
    · nlinarith only [hy,ht,show y ≤ -6 by omega]
    · nlinarith only [hy,ht,show 6 ≤ y by omega]
  have hzz : -3 ≤ z ∧ z ≤ 3 := by
    constructor <;> by_contra! h
    · nlinarith only [hz,ht,show z ≤ -4 by omega]
    · nlinarith only [hz,ht,show 4 ≤ z by omega]
  have ti := List.all_eq_true.mp table (x+19).toNat (List.mem_range.mpr (by omega))
  have tj := List.all_eq_true.mp ti (y+5).toNat (List.mem_range.mpr (by omega))
  have tk := List.all_eq_true.mp tj (z+3).toNat (List.mem_range.mpr (by omega))
  rw [show ((x+19).toNat:ℤ)-19 = x by omega,
      show ((y+5).toNat:ℤ)-5 = y by omega,
      show ((z+3).toNat:ℤ)-3 = z by omega] at tk
  unfold terminal at tk
  exact hne (of_decide_eq_true tk hn ha hb hc hd)

end Erdos699I3.Hessian.U837
