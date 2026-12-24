module

public import Erdos699.CubicU1016Ring

/-!
# An integer trace certificate for discriminant 1016

The trace differences for UV, 1/V and 1/U give coordinates on the
cone where multiplication by none of them decreases the height.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U1016

def tr (r : T) : ℤ := 3*r.1-r.2.1+13*r.2.2
def height (q : T) : ℤ := tr (mul q q)

private def diff (w r : T) : ℤ := tr (mul (mul w w) r) - tr r

private theorem difference (w q : T) :
    diff w (mul q q) = height (mul w q) - height q := by
  unfold diff height
  rw [mul_assoc,mul_assoc,← mul_assoc q w q,mul_comm q w,mul_assoc]

set_option maxHeartbeats 1100000 in
private theorem cone (r : T)
    (ha : 0 ≤ diff (mul u v) r) (hb : 0 ≤ diff iv r) (hc : 0 ≤ diff iu r) :
    tr r ^ 3 ≤ 447^3 * norm r := by
  let a := diff (mul u v) r
  let b := diff iv r
  let c := diff iu r
  have ha' : 0 ≤ a := ha
  have hb' : 0 ≤ b := hb
  have hc' : 0 ≤ c := hc
  have hid : 2556844512176889746141184 * (447^3 * norm r - tr r ^ 3) =
      335627082104716*a^3 +
      935941484526921*b^3 +
      1311288517340892*c^3 +
      2707256421936206946*a^2*b +
      5543390291615749134*a*b^2 +
      4153471219076122692*a^2*c +
      116067481908762716244*a*c^2 +
      5671943314460531046*b^2*c +
      216890196780676716738*b*c^2 +
      32919822875370287377692*a*b*c := by
    simp [a,b,c,diff,u,v,iu,iv,mul,tr,norm]
    ring
  have hp : 0 ≤ 2556844512176889746141184 * (447^3 * norm r - tr r ^ 3) := by
    rw [hid]
    positivity
  linarith only [hp]

private theorem bounded {q : T} (hn : norm q = 1)
    (ha : height q ≤ height (mul (mul u v) q))
    (hb : height q ≤ height (mul iv q))
    (hc : height q ≤ height (mul iu q)) :
    height q ≤ 447 := by
  have h (w : T) (hw : height q ≤ height (mul w q)) :
      0 ≤ diff w (mul q q) := by rw [difference]; omega
  have h1 : height q ^ 3 ≤ 447^3 * norm (mul q q) :=
    cone _ (h _ ha) (h _ hb) (h _ hc)
  rw [norm_mul,hn] at h1
  by_contra! hf
  have h2 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 448)
    (show (448:ℤ) ≤ height q by omega) 3
  omega

private theorem squares (x y z : ℤ) :
    2*height (x,y,z) = 4*(x+4*z)^2+2*(x+5*z-y)^2+8*y^2+16*(y-z)^2+48*z^2 := by
  simp only [height,tr,mul]
  ring

theorem height_nonneg (q : T) : 0 ≤ height q := by
  obtain ⟨x,y,z⟩ := q
  have h := squares x y z
  nlinarith only [h,sq_nonneg (x+4*z),sq_nonneg (x+5*z-y),sq_nonneg y,sq_nonneg (y-z),sq_nonneg z]

private def terminal (x y z : ℤ) : Bool :=
  let q : T := (x,y,z)
  decide (norm q = 1 → height q ≤ height (mul (mul u v) q) →
    height q ≤ height (mul iv q) → height q ≤ height (mul iu q) →
    height q ≤ height (mul u q) → q = one)

-- Center the first coordinate before enumerating the bounded ellipsoid.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem table :
    ((List.range 29).all fun i => (List.range 21).all fun j => (List.range 9).all fun k =>
      terminal ((i:ℤ)-14-4*((k:ℤ)-4)) ((j:ℤ)-10) ((k:ℤ)-4)) = true := by
  decide +kernel

/-- A strict height descent outside the identity. -/
theorem reduce_unit {q : T} (hn : norm q = 1) :
    q = one ∨ height (mul (mul u v) q) < height q ∨
      height (mul iv q) < height q ∨ height (mul iu q) < height q ∨
      height (mul u q) < height q := by
  by_contra! h
  obtain ⟨hne,ha,hb,hc,hd⟩ := h
  have ht := bounded hn ha hb hc
  obtain ⟨x,y,z⟩ := q
  have hs := squares x y z
  have bound (x : ℤ) (b : ℕ) (hh : x^2 < ((b:ℤ)+1)^2) :
      -(b:ℤ) ≤ x ∧ x ≤ b := by
    constructor <;> by_contra! h
    · nlinarith only [show x ≤ -((b:ℤ)+1) by omega,hh,show (0:ℤ) ≤ b by positivity]
    · nlinarith only [show x ≥ (b:ℤ)+1 by omega,hh,show (0:ℤ) ≤ b by positivity]
  have hx := bound (x+4*z) 14 (by
    norm_num; nlinarith only [ht,hs,sq_nonneg (x+5*z-y),sq_nonneg y,sq_nonneg (y-z),sq_nonneg z])
  have hy := bound y 10 (by
    norm_num; nlinarith only [ht,hs,sq_nonneg (x+4*z),sq_nonneg (x+5*z-y),sq_nonneg (y-z),sq_nonneg z])
  have hz := bound z 4 (by
    norm_num; nlinarith only [ht,hs,sq_nonneg (x+4*z),sq_nonneg (x+5*z-y),sq_nonneg (y-z),sq_nonneg y])
  have h1 := List.all_eq_true.mp table (x+4*z+14).toNat (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (y+10).toNat (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 (z+4).toNat (List.mem_range.mpr (by omega))
  rw [show ((z+4).toNat:ℤ)-4=z by omega,show ((y+10).toNat:ℤ)-10=y by omega,
      show ((x+4*z+14).toNat:ℤ)-14-4*z=x by omega] at h3
  exact hne (of_decide_eq_true h3 hn ha hb hc hd)

end Erdos699I3.Hessian.U1016
