module

public import Erdos699.CubicU568Ring

/-!
# An integer trace certificate for discriminant 568

The trace differences for V/U, 1/V and U give coordinates on the
cone where multiplication by none of them decreases the height.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U568

def tr (r : T) : ℤ := 3*r.1-r.2.1+13*r.2.2
def height (q : T) : ℤ := tr (mul q q)

private def diff (w r : T) : ℤ := tr (mul (mul w w) r) - tr r

private theorem difference (w q : T) :
    diff w (mul q q) = height (mul w q) - height q := by
  unfold diff height
  rw [mul_assoc,mul_assoc,← mul_assoc q w q,mul_comm q w,mul_assoc]

set_option maxHeartbeats 1100000 in
private theorem cone (r : T)
    (ha : 0 ≤ diff (mul v iu) r) (hb : 0 ≤ diff iv r) (hc : 0 ≤ diff u r) :
    tr r ^ 3 ≤ 131^3 * norm r := by
  let a := diff (mul v iu) r
  let b := diff iv r
  let c := diff u r
  have ha' : 0 ≤ a := ha
  have hb' : 0 ≤ b := hb
  have hc' : 0 ≤ c := hc
  have hid : 122828524003233792 * (131^3 * norm r - tr r ^ 3) =
      4340462711*a^3 + 23722457256*b^3 + 6639021792*c^3 +
      4846633719112*a^2*b + 14084395841058*a*b^2 +
      7701327740212*a^2*c + 44460279786674*a*c^2 +
      14757735888528*b^2*c + 152056215207400*b*c^2 + 8365245114546860*a*b*c := by
    simp [a,b,c,diff,u,v,iu,iv,mul,tr,norm]
    ring
  have hp : 0 ≤ 122828524003233792 * (131^3 * norm r - tr r ^ 3) := by
    rw [hid]
    positivity
  linarith only [hp]

private theorem bounded {q : T} (hn : norm q = 1)
    (ha : height q ≤ height (mul (mul v iu) q))
    (hb : height q ≤ height (mul iv q))
    (hc : height q ≤ height (mul u q)) :
    height q ≤ 131 := by
  have h (w : T) (hw : height q ≤ height (mul w q)) :
      0 ≤ diff w (mul q q) := by rw [difference]; omega
  have h1 : height q ^ 3 ≤ 131^3 * norm (mul q q) :=
    cone _ (h _ ha) (h _ hb) (h _ hc)
  rw [norm_mul,hn] at h1
  by_contra! hf
  have h2 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 132)
    (show (132:ℤ) ≤ height q by omega) 3
  omega

private theorem scale {q : T} :
    0 ≤ height q ∧ 3*q.1^2 ≤ 4*height q ∧ 3*q.2.1^2 ≤ height q ∧
      14*q.2.2^2 ≤ height q := by
  obtain ⟨x,y,z⟩ := q
  simp only [height,tr,mul]
  have hx := sq_nonneg (13*y-x-25*z)
  have hy := sq_nonneg (740*z+144*x)
  have hyy := sq_nonneg (3*x-y+13*z)
  have hz := sq_nonneg (146*z-62*y)
  have hzz := sq_nonneg (38*y-62*z)
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [hx,hy,sq_nonneg x]
  · linarith only [hx,hy,sq_nonneg x]
  · linarith only [hyy,hz,sq_nonneg y]
  · linarith only [hyy,hzz,sq_nonneg z]

theorem height_nonneg (q : T) : 0 ≤ height q := scale.1

private def terminal (x y z : ℤ) : Bool :=
  let q : T := (x,y,z)
  decide (norm q = 1 → height q ≤ height (mul (mul v iu) q) →
    height q ≤ height (mul iv q) → height q ≤ height (mul u q) →
    height q ≤ height (mul iu q) → q = one)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2300000 in
private theorem table :
    ((List.range 27).all fun i => (List.range 13).all fun j => (List.range 7).all fun k =>
      terminal ((i:ℤ)-13) ((j:ℤ)-6) ((k:ℤ)-3)) = true := by
  decide +kernel

/-- A strict height descent outside the identity. -/
theorem reduce_unit {q : T} (hn : norm q = 1) :
    q = one ∨ height (mul (mul v iu) q) < height q ∨
      height (mul iv q) < height q ∨ height (mul u q) < height q ∨
      height (mul iu q) < height q := by
  by_contra! h
  obtain ⟨hne,ha,hb,hc,hd⟩ := h
  have ht := bounded hn ha hb hc
  obtain ⟨x,y,z⟩ := q
  obtain ⟨-,hx,hy,hz⟩ := scale (q := (x,y,z))
  change 3*x^2 ≤ _ at hx
  change 3*y^2 ≤ _ at hy
  change 14*z^2 ≤ _ at hz
  have hxx : -13 ≤ x ∧ x ≤ 13 := by
    constructor <;> by_contra! h
    · nlinarith only [hx,ht,show x ≤ -14 by omega]
    · nlinarith only [hx,ht,show 14 ≤ x by omega]
  have hyy : -6 ≤ y ∧ y ≤ 6 := by
    constructor <;> by_contra! h
    · nlinarith only [hy,ht,show y ≤ -7 by omega]
    · nlinarith only [hy,ht,show 7 ≤ y by omega]
  have hzz : -3 ≤ z ∧ z ≤ 3 := by
    constructor <;> by_contra! h
    · nlinarith only [hz,ht,show z ≤ -4 by omega]
    · nlinarith only [hz,ht,show 4 ≤ z by omega]
  have ti := List.all_eq_true.mp table (x+13).toNat (List.mem_range.mpr (by omega))
  have tj := List.all_eq_true.mp ti (y+6).toNat (List.mem_range.mpr (by omega))
  have tk := List.all_eq_true.mp tj (z+3).toNat (List.mem_range.mpr (by omega))
  rw [show ((x+13).toNat:ℤ)-13 = x by omega,
      show ((y+6).toNat:ℤ)-6 = y by omega,
      show ((z+3).toNat:ℤ)-3 = z by omega] at tk
  unfold terminal at tk
  exact hne (of_decide_eq_true tk hn ha hb hc hd)

end Erdos699I3.Hessian.U568
