module

public import Erdos699.CubicU1944Ring

/-!
# An integer trace certificate for discriminant 1944

The trace differences for U, 1/V and V/U give coordinates on the
cone where multiplication by none of them decreases the height.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U1944

def tr (r : T) : ℤ := 3*r.1+18*r.2.2
def height (q : T) : ℤ := tr (mul q q)

private def diff (w r : T) : ℤ := tr (mul (mul w w) r) - tr r

private theorem difference (w q : T) :
    diff w (mul q q) = height (mul w q) - height q := by
  unfold diff height
  rw [mul_assoc,mul_assoc,← mul_assoc q w q,mul_comm q w,mul_assoc]

set_option maxHeartbeats 1100000 in
private theorem cone (r : T)
    (ha : 0 ≤ diff u r) (hb : 0 ≤ diff iv r) (hc : 0 ≤ diff (mul iu v) r) :
    tr r ^ 3 ≤ 2673^3 * norm r := by
  let a := diff u r
  let b := diff iv r
  let c := diff (mul iu v) r
  have ha' : 0 ≤ a := ha
  have hb' : 0 ≤ b := hb
  have hc' : 0 ≤ c := hc
  have hid : 503527559341335230645489664 * (2673^3 * norm r - tr r ^ 3) =
      2245888245388888*a^3 +
      1661150249988733*b^3 +
      14885912865250304*c^3 +
      2290027139482789286922*a^2*b +
      175533582983414944512*a*b^2 +
      24267584317203286813392*a^2*c +
      413799642587160573528*a*c^2 +
      108240868828052888460*b^2*c +
      412476408378205772826*b*c^2 +
      11423162602005788393135868*a*b*c := by
    simp [a,b,c,diff,u,v,iu,iv,mul,tr,norm]
    ring
  have hp : 0 ≤ 503527559341335230645489664 * (2673^3 * norm r - tr r ^ 3) := by
    rw [hid]
    positivity
  linarith only [hp]

private theorem bounded {q : T} (hn : norm q = 1)
    (ha : height q ≤ height (mul u q))
    (hb : height q ≤ height (mul iv q))
    (hc : height q ≤ height (mul (mul iu v) q)) :
    height q ≤ 2673 := by
  have h (w : T) (hw : height q ≤ height (mul w q)) :
      0 ≤ diff w (mul q q) := by rw [difference]; omega
  have h1 : height q ^ 3 ≤ 2673^3 * norm (mul q q) :=
    cone _ (h _ ha) (h _ hb) (h _ hc)
  rw [norm_mul,hn] at h1
  by_contra! hf
  have h2 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2674)
    (show (2674:ℤ) ≤ height q by omega) 3
  omega

private theorem squares (x y z : ℤ) :
    height (x,y,z) = 3*(x+6*z)^2+18*(y-z)^2+36*z^2 := by
  simp only [height,tr,mul]
  ring

theorem height_nonneg (q : T) : 0 ≤ height q := by
  obtain ⟨x,y,z⟩ := q
  rw [squares]
  positivity

private def terminal (x y z : ℤ) : Bool :=
  let q : T := (x,y,z)
  decide (norm q = 1 → height q ≤ height (mul u q) →
    height q ≤ height (mul iv q) → height q ≤ height (mul (mul iu v) q) →
    height q ≤ height (mul iu q) → q = one)

-- Use the centered coordinates of the three squares above.
private def test (r s z : ℤ) : Bool :=
  decide (2673 < 3*r^2+18*s^2+36*z^2) || terminal (r-6*z) (s+z) z

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem table :
    ((List.range 59).all fun i => (List.range 25).all fun j => (List.range 17).all fun k =>
      test ((i:ℤ)-29) ((j:ℤ)-12) ((k:ℤ)-8)) = true := by
  decide +kernel

/-- A strict height descent outside the identity. -/
theorem reduce_unit {q : T} (hn : norm q = 1) :
    q = one ∨ height (mul u q) < height q ∨
      height (mul iv q) < height q ∨ height (mul (mul iu v) q) < height q ∨
      height (mul iu q) < height q := by
  by_contra! h
  obtain ⟨hne,ha,hb,hc,hd⟩ := h
  have ht := bounded hn ha hb hc
  obtain ⟨x,y,z⟩ := q
  rw [squares] at ht
  have bound (x : ℤ) (b : ℕ) (hh : x^2 < ((b:ℤ)+1)^2) :
      -(b:ℤ) ≤ x ∧ x ≤ b := by
    constructor <;> by_contra! h
    · nlinarith only [show x ≤ -((b:ℤ)+1) by omega,hh,show (0:ℤ) ≤ b by positivity]
    · nlinarith only [show x ≥ (b:ℤ)+1 by omega,hh,show (0:ℤ) ≤ b by positivity]
  have hx := bound (x+6*z) 29 (by norm_num; nlinarith only [ht,sq_nonneg (y-z),sq_nonneg z])
  have hy := bound (y-z) 12 (by norm_num; nlinarith only [ht,sq_nonneg (x+6*z),sq_nonneg z])
  have hz := bound z 8 (by norm_num; nlinarith only [ht,sq_nonneg (x+6*z),sq_nonneg (y-z)])
  have h1 := List.all_eq_true.mp table (x+6*z+29).toNat (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (y-z+12).toNat (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 (z+8).toNat (List.mem_range.mpr (by omega))
  rw [show ((x+6*z+29).toNat:ℤ)-29=x+6*z by omega,
      show ((y-z+12).toNat:ℤ)-12=y-z by omega,show ((z+8).toNat:ℤ)-8=z by omega] at h3
  unfold test at h3
  have h4 := (Bool.or_eq_true_iff.mp h3).resolve_left (fun h => (not_lt.mpr ht) (of_decide_eq_true h))
  rw [add_sub_cancel_right,sub_add_cancel] at h4
  exact hne (of_decide_eq_true h4 hn ha hb hc hd)

end Erdos699I3.Hessian.U1944
