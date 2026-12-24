module

public import Erdos699.CubicUnitsRing

/-!
# Reducing units by the trace of their square

Three multipliers suffice away from a bounded set. In the cone where none
decreases the trace, the coefficients of 65³ N(r) − Tr(r)³ are positive
in the three trace differences, with r = q². The two identities below
check these certificates directly in the power basis.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Units

def tr (s : Bool) (r : T) : ℤ :=
  if s then 3*r.1-r.2.1+11*r.2.2 else 3*r.1+8*r.2.2

def height (s : Bool) (q : T) : ℤ := tr s (mul s q q)

private def diff (s : Bool) (w r : T) : ℤ := tr s (mul s (mul s w w) r) - tr s r

private theorem difference (s : Bool) (w q : T) :
    diff s w (mul s q q) = height s (mul s w q) - height s q := by
  unfold diff height
  rw [mul_assoc,mul_assoc,← mul_assoc s q w q,mul_comm s q w,mul_assoc]

set_option maxHeartbeats 1100000 in
private theorem cone229 (r : T)
    (ha : 0 ≤ diff false (iv false) r)
    (hb : 0 ≤ diff false (iu false) r)
    (hc : 0 ≤ diff false (mul false (u false) (v false)) r) :
    tr false r ^ 3 ≤ 65^3 * norm false r := by
  let a := diff false (iv false) r
  let b := diff false (iu false) r
  let c := diff false (mul false (u false) (v false)) r
  have ha' : 0 ≤ a := ha
  have hb' : 0 ≤ b := hb
  have hc' : 0 ≤ c := hc
  have hid : 169176787456 * (65^3 * norm false r - tr false r ^ 3) =
      231311289*a^3 +
      2196288024*b^3 +
      117036387*c^3 +
      17024059552*a^2*b +
      48648532412*a*b^2 +
      12286793909*a^2*c +
      9145003543*a*c^2 +
      40668336124*b^2*c +
      11544395408*b*c^2 +
      851612374808*a*b*c := by
    simp [a,b,c,diff,u,v,iu,iv,mul,tr,norm]
    ring
  have hp : 0 ≤ 169176787456 * (65^3 * norm false r - tr false r ^ 3) := by
    rw [hid]
    positivity
  linarith only [hp]

set_option maxHeartbeats 1100000 in
private theorem cone469 (r : T)
    (ha : 0 ≤ diff true (iv true) r)
    (hb : 0 ≤ diff true (iu true) r)
    (hc : 0 ≤ diff true (mul true (u true) (v true)) r) :
    tr true r ^ 3 ≤ 65^3 * norm true r := by
  let a := diff true (iv true) r
  let b := diff true (iu true) r
  let c := diff true (mul true (u true) (v true)) r
  have ha' : 0 ≤ a := ha
  have hb' : 0 ≤ b := hb
  have hc' : 0 ≤ c := hc
  have hid : 51618524978732544 * (65^3 * norm true r - tr true r ^ 3) =
      37369792000*a^3 +
      307186020864*b^3 +
      10838812343*c^3 +
      20955303795200*a^2*b +
      216311007060480*a*b^2 +
      9915563457600*a^2*c +
      6973743372720*a*c^2 +
      198339609515136*b^2*c +
      8130714947288*b*c^2 +
      4952151508671680*a*b*c := by
    simp [a,b,c,diff,u,v,iu,iv,mul,tr,norm]
    ring
  have hp : 0 ≤ 51618524978732544 * (65^3 * norm true r - tr true r ^ 3) := by
    rw [hid]
    positivity
  linarith only [hp]

private theorem bounded {s : Bool} {q : T} (hn : norm s q = 1)
    (ha : height s q ≤ height s (mul s (iv s) q))
    (hb : height s q ≤ height s (mul s (iu s) q))
    (hc : height s q ≤ height s (mul s (mul s (u s) (v s)) q)) :
    height s q ≤ 65 := by
  have h (w : T) (hw : height s q ≤ height s (mul s w q)) :
      0 ≤ diff s w (mul s q q) := by rw [difference]; omega
  have h1 : height s q ^ 3 ≤ 65^3 * norm s (mul s q q) := by
    cases s
    · exact cone229 _ (h _ ha) (h _ hb) (h _ hc)
    · exact cone469 _ (h _ ha) (h _ hb) (h _ hc)
  rw [norm_mul,hn] at h1
  by_contra! hf
  have h2 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 66)
    (show (66:ℤ) ≤ height s q by omega) 3
  omega

private theorem scale {s : Bool} {q : T} :
    0 ≤ height s q ∧ 3*q.1^2 ≤ 4*height s q ∧ 7*q.2.1^2 ≤ height s q ∧
      9*q.2.2^2 ≤ height s q := by
  obtain ⟨x,y,z⟩ := q
  cases s
  · simp only [height,tr,mul,Bool.false_eq_true,↓reduceIte]
    have hx := sq_nonneg (8*y+3*z)
    have hy := sq_nonneg (247*z+64*x)
    have hyy := sq_nonneg (3*x+8*z)
    have hz := sq_nonneg (32*z+9*y)
    have hzz := sq_nonneg (8*y+3*z)
    refine ⟨?_,?_,?_,?_⟩
    · linarith only [hx,hy,sq_nonneg x]
    · linarith only [hx,hy,sq_nonneg x]
    · linarith only [hyy,hz,sq_nonneg y]
    · linarith only [hyy,hzz,sq_nonneg z]
  · simp only [height,tr,mul,↓reduceIte]
    have hx := sq_nonneg (11*y-x-4*z)
    have hy := sq_nonneg (589*z+117*x)
    have hyy := sq_nonneg (3*x-y+11*z)
    have hz := sq_nonneg (44*z-y)
    have hzz := sq_nonneg (32*y-z)
    refine ⟨?_,?_,?_,?_⟩
    · linarith only [hx,hy,sq_nonneg x]
    · linarith only [hx,hy,sq_nonneg x]
    · linarith only [hyy,hz,sq_nonneg y]
    · linarith only [hyy,hzz,sq_nonneg z]

theorem height_nonneg (s : Bool) (q : T) : 0 ≤ height s q := scale.1

private def terminal (s : Bool) (x y z : ℤ) : Bool :=
  let q : T := (x,y,z)
  decide (norm s q = 1 → height s q ≤ height s (mul s (iv s) q) →
    height s q ≤ height s (mul s (iu s) q) →
    height s q ≤ height s (mul s (mul s (u s) (v s)) q) →
    height s q ≤ height s (mul s (u s) q) → q = one)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1300000 in
private theorem table (s : Bool) :
    ((List.range 19).all fun i => (List.range 7).all fun j => (List.range 5).all fun k =>
      terminal s ((i:ℤ)-9) ((j:ℤ)-3) ((k:ℤ)-2)) = true := by
  cases s <;> decide +kernel

/-- Either a norm-one element is the identity or one of four fixed units
decreases the trace of its square. -/
theorem reduce_unit {s : Bool} {q : T} (hn : norm s q = 1) :
    q = one ∨ height s (mul s (iv s) q) < height s q ∨
      height s (mul s (iu s) q) < height s q ∨
      height s (mul s (mul s (u s) (v s)) q) < height s q ∨
      height s (mul s (u s) q) < height s q := by
  by_contra! h
  obtain ⟨hne,ha,hb,hc,hd⟩ := h
  have ht := bounded hn ha hb hc
  obtain ⟨x,y,z⟩ := q
  obtain ⟨-,hx,hy,hz⟩ := scale (s := s) (q := (x,y,z))
  change 3*x^2 ≤ _ at hx
  change 7*y^2 ≤ _ at hy
  change 9*z^2 ≤ _ at hz
  have hxx : -9 ≤ x ∧ x ≤ 9 := by
    constructor <;> by_contra! h
    · nlinarith only [hx,ht,show x ≤ -10 by omega]
    · nlinarith only [hx,ht,show 10 ≤ x by omega]
  have hyy : -3 ≤ y ∧ y ≤ 3 := by
    constructor <;> by_contra! h
    · nlinarith only [hy,ht,show y ≤ -4 by omega]
    · nlinarith only [hy,ht,show 4 ≤ y by omega]
  have hzz : -2 ≤ z ∧ z ≤ 2 := by
    constructor <;> by_contra! h
    · nlinarith only [hz,ht,show z ≤ -3 by omega]
    · nlinarith only [hz,ht,show 3 ≤ z by omega]
  have ti := List.all_eq_true.mp (table s) (x+9).toNat (List.mem_range.mpr (by omega))
  have tj := List.all_eq_true.mp ti (y+3).toNat (List.mem_range.mpr (by omega))
  have tk := List.all_eq_true.mp tj (z+2).toNat (List.mem_range.mpr (by omega))
  rw [show ((x+9).toNat:ℤ)-9 = x by omega,
      show ((y+3).toNat:ℤ)-3 = y by omega,
      show ((z+2).toNat:ℤ)-2 = z by omega] at tk
  unfold terminal at tk
  exact hne (of_decide_eq_true tk hn ha hb hc hd)

end Erdos699I3.Hessian.Units
