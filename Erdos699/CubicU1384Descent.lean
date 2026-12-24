module

public import Erdos699.CubicU1384Ring

/-!
# An integer trace certificate for discriminant 1384

The trace differences for UV, 1/V and 1/U give coordinates on the
cone where multiplication by none of them decreases the height.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U1384

def tr (r : T) : ℤ := 3*r.1+5*r.2.1+29*r.2.2
def height (q : T) : ℤ := tr (mul q q)

private def diff (w r : T) : ℤ := tr (mul (mul w w) r) - tr r

private theorem difference (w q : T) :
    diff w (mul q q) = height (mul w q) - height q := by
  unfold diff height
  rw [mul_assoc,mul_assoc,← mul_assoc q w q,mul_comm q w,mul_assoc]

set_option maxHeartbeats 1100000 in
private theorem cone (r : T)
    (ha : 0 ≤ diff (mul u v) r) (hb : 0 ≤ diff iv r) (hc : 0 ≤ diff iu r) :
    tr r ^ 3 ≤ 236^3 * norm r := by
  let a := diff (mul u v) r
  let b := diff iv r
  let c := diff iu r
  have ha' : 0 ≤ a := ha
  have hb' : 0 ≤ b := hb
  have hc' : 0 ≤ c := hc
  have hid : 2505118268403782322212864 * (236^3 * norm r - tr r ^ 3) =
      66491479931871*a^3 +
      953954181701845*b^3 +
      120700096899432*c^3 +
      570512717080134055*a^2*b +
      2551881555919477349*a*b^2 +
      570997978910185534*a^2*c +
      7022405950777666388*a*c^2 +
      2995781310374275950*b^2*c +
      7223261473998858044*b*c^2 +
      4539203322453595936052*a*b*c := by
    simp [a,b,c,diff,u,v,iu,iv,mul,tr,norm]
    ring
  have hp : 0 ≤ 2505118268403782322212864 * (236^3 * norm r - tr r ^ 3) := by
    rw [hid]
    positivity
  linarith only [hp]

private theorem bounded {q : T} (hn : norm q = 1)
    (ha : height q ≤ height (mul (mul u v) q))
    (hb : height q ≤ height (mul iv q))
    (hc : height q ≤ height (mul iu q)) :
    height q ≤ 236 := by
  have h (w : T) (hw : height q ≤ height (mul w q)) :
      0 ≤ diff w (mul q q) := by rw [difference]; omega
  have h1 : height q ^ 3 ≤ 236^3 * norm (mul q q) :=
    cone _ (h _ ha) (h _ hb) (h _ hc)
  rw [norm_mul,hn] at h1
  by_contra! hf
  have h2 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 237)
    (show (237:ℤ) ≤ height q by omega) 3
  omega

-- In the basis 1, θ−2, θ²−5θ−1 the trace form has small cross terms.
private theorem squares (x y z : ℤ) :
    2*height (x,y,z) = 4*(x+2*y+11*z)^2+32*(y+5*z)^2+36*z^2+
      (x+z)^2+(x+2*y+13*z)^2+6*(y+4*z)^2 := by
  simp only [height,tr,mul]
  ring

theorem height_nonneg (q : T) : 0 ≤ height q := by
  obtain ⟨x,y,z⟩ := q
  have h := squares x y z
  nlinarith only [h,sq_nonneg (x+2*y+11*z),sq_nonneg (y+5*z),sq_nonneg z,
    sq_nonneg (x+z),sq_nonneg (x+2*y+13*z),sq_nonneg (y+4*z)]

private def terminal (x y z : ℤ) : Bool :=
  let q : T := (x,y,z)
  decide (norm q = 1 → height q ≤ height (mul (mul u v) q) →
    height q ≤ height (mul iv q) → height q ≤ height (mul iu q) → q = one)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem table :
    ((List.range 21).all fun i => (List.range 7).all fun j => (List.range 7).all fun k =>
      terminal ((i:ℤ)-10-2*((j:ℤ)-3)-((k:ℤ)-3))
        ((j:ℤ)-3-5*((k:ℤ)-3)) ((k:ℤ)-3)) = true := by
  decide +kernel

/-- A strict height descent outside the identity. -/
theorem reduce_unit {q : T} (hn : norm q = 1) :
    q = one ∨ height (mul (mul u v) q) < height q ∨
      height (mul iv q) < height q ∨ height (mul iu q) < height q := by
  by_contra! h
  obtain ⟨hne,ha,hb,hc⟩ := h
  have ht := bounded hn ha hb hc
  obtain ⟨x,y,z⟩ := q
  have hs := squares x y z
  have bound (x : ℤ) (b : ℕ) (hh : x^2 < ((b:ℤ)+1)^2) :
      -(b:ℤ) ≤ x ∧ x ≤ b := by
    constructor <;> by_contra! h
    · nlinarith only [show x ≤ -((b:ℤ)+1) by omega,hh,show (0:ℤ) ≤ b by positivity]
    · nlinarith only [show x ≥ (b:ℤ)+1 by omega,hh,show (0:ℤ) ≤ b by positivity]
  have hx := bound (x+2*y+11*z) 10 (by
    norm_num
    nlinarith only [ht,hs,sq_nonneg (y+5*z),sq_nonneg z,sq_nonneg (x+z),
      sq_nonneg (x+2*y+13*z),sq_nonneg (y+4*z)])
  have hy := bound (y+5*z) 3 (by
    norm_num
    nlinarith only [ht,hs,sq_nonneg (x+2*y+11*z),sq_nonneg z,sq_nonneg (x+z),
      sq_nonneg (x+2*y+13*z),sq_nonneg (y+4*z)])
  have hz := bound z 3 (by
    norm_num
    nlinarith only [ht,hs,sq_nonneg (x+2*y+11*z),sq_nonneg (y+5*z),sq_nonneg (x+z),
      sq_nonneg (x+2*y+13*z),sq_nonneg (y+4*z)])
  have h1 := List.all_eq_true.mp table (x+2*y+11*z+10).toNat (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (y+5*z+3).toNat (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 (z+3).toNat (List.mem_range.mpr (by omega))
  rw [show ((z+3).toNat:ℤ)-3=z by omega,
      show ((y+5*z+3).toNat:ℤ)-3=y+5*z by omega,
      show ((x+2*y+11*z+10).toNat:ℤ)-10-2*(y+5*z)-z=x by omega,
      show y+5*z-5*z=y by omega] at h3
  exact hne (of_decide_eq_true h3 hn ha hb hc)

end Erdos699I3.Hessian.U1384
