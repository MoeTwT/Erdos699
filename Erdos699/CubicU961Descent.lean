module

public import Erdos699.CubicU961Ring

/-!
# An integer trace certificate for discriminant 961

The trace differences for 1/U, 1/V and UV give coordinates on the
cone where multiplication by none of them decreases the height.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U961

def tr (r : T) : ℤ := 3*r.1-r.2.1-5*r.2.2
def height (q : T) : ℤ := tr (mul q q)

private def diff (w r : T) : ℤ := tr (mul (mul w w) r) - tr r

private theorem difference (w q : T) :
    diff w (mul q q) = height (mul w q) - height q := by
  unfold diff height
  rw [mul_assoc,mul_assoc,← mul_assoc q w q,mul_comm q w,mul_assoc]

set_option maxHeartbeats 1100000 in
private theorem cone (r : T)
    (ha : 0 ≤ diff iu r) (hb : 0 ≤ diff iv r) (hc : 0 ≤ diff (mul u v) r) :
    tr r ^ 3 ≤ 187^3 * norm r := by
  let a := diff iu r
  let b := diff iv r
  let c := diff (mul u v) r
  have ha' : 0 ≤ a := ha
  have hb' : 0 ≤ b := hb
  have hc' : 0 ≤ c := hc
  have hid : 36267549994341309513728 * (187^3 * norm r - tr r ^ 3) =
      12659422679*a^3 +
      12659422679*b^3 +
      12659422679*c^3 +
      7491571006401917*a^2*b +
      6516429151700221*a*b^2 +
      6516429151700221*a^2*c +
      7491571006401917*a*c^2 +
      7491571006401917*b^2*c +
      6516429151700221*b*c^2 +
      17818580337251200178*a*b*c := by
    simp [a,b,c,diff,u,v,iu,iv,mul,tr,norm]
    ring
  have hp : 0 ≤ 36267549994341309513728 * (187^3 * norm r - tr r ^ 3) := by
    rw [hid]
    positivity
  linarith only [hp]

private theorem bounded {q : T} (hn : norm q = 1)
    (ha : height q ≤ height (mul iu q))
    (hb : height q ≤ height (mul iv q))
    (hc : height q ≤ height (mul (mul u v) q)) :
    height q ≤ 187 := by
  have h (w : T) (hw : height q ≤ height (mul w q)) :
      0 ≤ diff w (mul q q) := by rw [difference]; omega
  have h1 : height q ^ 3 ≤ 187^3 * norm (mul q q) :=
    cone _ (h _ ha) (h _ hb) (h _ hc)
  rw [norm_mul,hn] at h1
  by_contra! hf
  have h2 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 188)
    (show (188:ℤ) ≤ height q by omega) 3
  omega

private theorem scale {q : T} :
    0 ≤ height q ∧ 31*q.1^2 ≤ 15*height q ∧ 31*q.2.1^2 ≤ 2*height q ∧
      31*q.2.2^2 ≤ 2*height q := by
  obtain ⟨x,y,z⟩ := q
  simp only [height,tr,mul]
  have hx := sq_nonneg (21*y-x+12*z)
  have hx' := sq_nonneg (x-5*z)
  have hu := sq_nonneg (3*x-y-5*z)
  have hy := sq_nonneg (y+2*z)
  have hz := sq_nonneg (2*y+z)
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [hx,hx',sq_nonneg x]
  · linarith only [hx,hx']
  · linarith only [hu,hy]
  · linarith only [hu,hz]

theorem height_nonneg (q : T) : 0 ≤ height q := scale.1

private def terminal (x y z : ℤ) : Bool :=
  let q : T := (x,y,z)
  decide (norm q = 1 → height q ≤ height (mul iu q) →
    height q ≤ height (mul iv q) → height q ≤ height (mul (mul u v) q) → q = one)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2300000 in
private theorem table :
    ((List.range 19).all fun i => (List.range 7).all fun j => (List.range 7).all fun k =>
      terminal ((i:ℤ)-9) ((j:ℤ)-3) ((k:ℤ)-3)) = true := by
  decide +kernel

/-- A strict height descent outside the identity. -/
theorem reduce_unit {q : T} (hn : norm q = 1) :
    q = one ∨ height (mul iu q) < height q ∨
      height (mul iv q) < height q ∨ height (mul (mul u v) q) < height q := by
  by_contra! h
  obtain ⟨hne,ha,hb,hc⟩ := h
  have ht := bounded hn ha hb hc
  obtain ⟨x,y,z⟩ := q
  obtain ⟨-,hx,hy,hz⟩ := scale (q := (x,y,z))
  change 31*x^2 ≤ _ at hx
  change 31*y^2 ≤ _ at hy
  change 31*z^2 ≤ _ at hz
  have hxx : -9 ≤ x ∧ x ≤ 9 := by
    constructor <;> by_contra! h
    · nlinarith only [hx,ht,show x ≤ -10 by omega]
    · nlinarith only [hx,ht,show 10 ≤ x by omega]
  have hyy : -3 ≤ y ∧ y ≤ 3 := by
    constructor <;> by_contra! h
    · nlinarith only [hy,ht,show y ≤ -4 by omega]
    · nlinarith only [hy,ht,show 4 ≤ y by omega]
  have hzz : -3 ≤ z ∧ z ≤ 3 := by
    constructor <;> by_contra! h
    · nlinarith only [hz,ht,show z ≤ -4 by omega]
    · nlinarith only [hz,ht,show 4 ≤ z by omega]
  have ti := List.all_eq_true.mp table (x+9).toNat (List.mem_range.mpr (by omega))
  have tj := List.all_eq_true.mp ti (y+3).toNat (List.mem_range.mpr (by omega))
  have tk := List.all_eq_true.mp tj (z+3).toNat (List.mem_range.mpr (by omega))
  rw [show ((x+9).toNat:ℤ)-9 = x by omega,
      show ((y+3).toNat:ℤ)-3 = y by omega,
      show ((z+3).toNat:ℤ)-3 = z by omega] at tk
  unfold terminal at tk
  exact hne (of_decide_eq_true tk hn ha hb hc)

end Erdos699I3.Hessian.U961
