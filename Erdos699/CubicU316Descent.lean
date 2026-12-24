module

public import Erdos699.CubicU316Ring

/-!
# An integer trace certificate for discriminant 316

The trace differences for U, 1/(UV) and V give coordinates on the
cone where multiplication by none of them decreases the height.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U316

def tr (r : T) : ℤ := 3*r.1-r.2.1+9*r.2.2
def height (q : T) : ℤ := tr (mul q q)

private def diff (w r : T) : ℤ := tr (mul (mul w w) r) - tr r

private theorem difference (w q : T) :
    diff w (mul q q) = height (mul w q) - height q := by
  unfold diff height
  rw [mul_assoc,mul_assoc,← mul_assoc q w q,mul_comm q w,mul_assoc]

set_option maxHeartbeats 1100000 in
private theorem cone (r : T)
    (ha : 0 ≤ diff u r) (hb : 0 ≤ diff (mul iu iv) r) (hc : 0 ≤ diff v r) :
    tr r ^ 3 ≤ 35^3 * norm r := by
  let a := diff u r
  let b := diff (mul iu iv) r
  let c := diff v r
  have ha' : 0 ≤ a := ha
  have hb' : 0 ≤ b := hb
  have hc' : 0 ≤ c := hc
  have hid : 26190666496000 * (35^3 * norm r - tr r ^ 3) =
      4645311*a^3 + 8448693*b^3 + 43844625*c^3 +
      14045851361*a^2*b + 3077905387*a*b^2 +
      18243192195*a^2*c + 9318810925*a*c^2 +
      2868130605*b^2*c + 7508023225*b*c^2 + 905804824630*a*b*c := by
    simp [a,b,c,diff,u,v,iu,iv,mul,tr,norm]
    ring
  have hp : 0 ≤ 26190666496000 * (35^3 * norm r - tr r ^ 3) := by
    rw [hid]
    positivity
  linarith only [hp]

private theorem bounded {q : T} (hn : norm q = 1)
    (ha : height q ≤ height (mul u q))
    (hb : height q ≤ height (mul (mul iu iv) q))
    (hc : height q ≤ height (mul v q)) :
    height q ≤ 35 := by
  have h (w : T) (hw : height q ≤ height (mul w q)) :
      0 ≤ diff w (mul q q) := by rw [difference]; omega
  have h1 : height q ^ 3 ≤ 35^3 * norm (mul q q) :=
    cone _ (h _ ha) (h _ hb) (h _ hc)
  rw [norm_mul,hn] at h1
  by_contra! hf
  have h2 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 36)
    (show (36:ℤ) ≤ height q by omega) 3
  omega

private theorem scale {q : T} :
    0 ≤ height q ∧ q.1^2 ≤ 2*height q ∧ 7*q.2.1^2 ≤ height q ∧
      12*q.2.2^2 ≤ height q := by
  obtain ⟨x,y,z⟩ := q
  simp only [height,tr,mul]
  have hx := sq_nonneg (9*y-x-7*z)
  have hy := sq_nonneg (320*z+74*x)
  have hyy := sq_nonneg (3*x-y+9*z)
  have hz := sq_nonneg (42*z-12*y)
  have hzz := sq_nonneg (26*y-12*z)
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [hx,hy,sq_nonneg x]
  · linarith only [hx,hy,sq_nonneg x]
  · linarith only [hyy,hz,sq_nonneg y]
  · linarith only [hyy,hzz,sq_nonneg z]

theorem height_nonneg (q : T) : 0 ≤ height q := scale.1

private def terminal (x y z : ℤ) : Bool :=
  let q : T := (x,y,z)
  decide (norm q = 1 → height q ≤ height (mul u q) →
    height q ≤ height (mul (mul iu iv) q) → height q ≤ height (mul v q) → q = one)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2300000 in
private theorem table :
    ((List.range 17).all fun i => (List.range 5).all fun j => (List.range 3).all fun k =>
      terminal ((i:ℤ)-8) ((j:ℤ)-2) ((k:ℤ)-1)) = true := by
  decide +kernel

/-- A strict height descent outside the identity. -/
theorem reduce_unit {q : T} (hn : norm q = 1) :
    q = one ∨ height (mul u q) < height q ∨
      height (mul (mul iu iv) q) < height q ∨ height (mul v q) < height q := by
  by_contra! h
  obtain ⟨hne,ha,hb,hc⟩ := h
  have ht := bounded hn ha hb hc
  obtain ⟨x,y,z⟩ := q
  obtain ⟨-,hx,hy,hz⟩ := scale (q := (x,y,z))
  change x^2 ≤ _ at hx
  change 7*y^2 ≤ _ at hy
  change 12*z^2 ≤ _ at hz
  have hxx : -8 ≤ x ∧ x ≤ 8 := by
    constructor <;> by_contra! h
    · nlinarith only [hx,ht,show x ≤ -9 by omega]
    · nlinarith only [hx,ht,show 9 ≤ x by omega]
  have hyy : -2 ≤ y ∧ y ≤ 2 := by
    constructor <;> by_contra! h
    · nlinarith only [hy,ht,show y ≤ -3 by omega]
    · nlinarith only [hy,ht,show 3 ≤ y by omega]
  have hzz : -1 ≤ z ∧ z ≤ 1 := by
    constructor <;> by_contra! h
    · nlinarith only [hz,ht,show z ≤ -2 by omega]
    · nlinarith only [hz,ht,show 2 ≤ z by omega]
  have ti := List.all_eq_true.mp table (x+8).toNat (List.mem_range.mpr (by omega))
  have tj := List.all_eq_true.mp ti (y+2).toNat (List.mem_range.mpr (by omega))
  have tk := List.all_eq_true.mp tj (z+1).toNat (List.mem_range.mpr (by omega))
  rw [show ((x+8).toNat:ℤ)-8 = x by omega,
      show ((y+2).toNat:ℤ)-2 = y by omega,
      show ((z+1).toNat:ℤ)-1 = z by omega] at tk
  unfold terminal at tk
  exact hne (of_decide_eq_true tk hn ha hb hc)

end Erdos699I3.Hessian.U316
