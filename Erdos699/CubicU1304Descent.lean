module

public import Erdos699.CubicU1304Ring

/-!
# An integer trace certificate for discriminant 1304

The trace differences for U/V, 1/U and V give coordinates on the
cone where multiplication by none of them decreases the height.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U1304

def tr (r : T) : ℤ := 3*r.1+8*r.2.1+82*r.2.2
def height (q : T) : ℤ := tr (mul q q)

private def diff (w r : T) : ℤ := tr (mul (mul w w) r) - tr r

private theorem difference (w q : T) :
    diff w (mul q q) = height (mul w q) - height q := by
  unfold diff height
  rw [mul_assoc,mul_assoc,← mul_assoc q w q,mul_comm q w,mul_assoc]

set_option maxHeartbeats 2600000 in
private theorem cone (r : T)
    (ha : 0 ≤ diff (mul u iv) r) (hb : 0 ≤ diff iu r) (hc : 0 ≤ diff v r) :
    tr r ^ 3 ≤ 2685^3 * norm r := by
  let a := diff (mul u iv) r
  let b := diff iu r
  let c := diff v r
  have ha' : 0 ≤ a := ha
  have hb' : 0 ≤ b := hb
  have hc' : 0 ≤ c := hc
  have hid : 3363810716761840169108181504000 * (2685^3 * norm r - tr r ^ 3) =
      1165442219921287000*a^3 +
      48329894750858973792*b^3 +
      105165775617174352223*c^3 +
      321560786894466168471600*a^2*b +
      245583225942903939664695960*a*b^2 +
      298707054532482572406150*a^2*c +
      2738791719645380955086160*a*c^2 +
      688441970783822423830018614*b^2*c +
      3183854856457849078503996*b*c^2 +
      82171478597154577841958001380*a*b*c := by
    simp [a,b,c,diff,u,v,iu,iv,mul,tr,norm]
    ring
  have hp : 0 ≤ 3363810716761840169108181504000 * (2685^3 * norm r - tr r ^ 3) := by
    rw [hid]
    positivity
  linarith only [hp]

private theorem bounded {q : T} (hn : norm q = 1)
    (ha : height q ≤ height (mul (mul u iv) q))
    (hb : height q ≤ height (mul iu q))
    (hc : height q ≤ height (mul v q)) :
    height q ≤ 2685 := by
  have h (w : T) (hw : height q ≤ height (mul w q)) :
      0 ≤ diff w (mul q q) := by rw [difference]; omega
  have h1 : height q ^ 3 ≤ 2685^3 * norm (mul q q) :=
    cone _ (h _ ha) (h _ hb) (h _ hc)
  rw [norm_mul,hn] at h1
  by_contra! hf
  have h2 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2686)
    (show (2686:ℤ) ≤ height q by omega) 3
  omega

-- The basis vectors are 1, −π and u. Use the sum of the first
-- and third coordinates as t so that the norm fixes t modulo four.
private def point (t y z : ℤ) : T := (t-6*y-4*z,-8*y-9*z,y+z)

private theorem coords (x y z : ℤ) :
    point (x+2*y+22*z) (y+9*z) (-y-8*z) = (x,y,z) := by
  simp only [point,Prod.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> ring

private theorem squares (t y z : ℤ) :
    let h := height (point t y z)
    638*h=1793*t^2+(116*z-11*t)^2+116*(11*y-4*z)^2 ∧
    51*h=17*(3*t-2*z)^2+(34*z-12*y)^2+978*y^2 ∧
    33*h=11*(3*t-2*z)^2+6*(11*y-4*z)^2+652*z^2 := by
  simp only [height,tr,mul,point]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem height_nonneg (q : T) : 0 ≤ height q := by
  obtain ⟨x,y,z⟩ := q
  rw [← coords x y z]
  have h := (squares (x+2*y+22*z) (y+9*z) (-y-8*z)).1
  have hp : 0 ≤ 638*height (point (x+2*y+22*z) (y+9*z) (-y-8*z)) := by
    rw [h]
    positivity
  omega

private theorem residue_four : ∀ x y z : ZMod 4,
    x^3+2*y^3+4*z^3+8*x^2*y-9*x*y^2+82*x^2*z+49*x*z^2+16*y^2*z-18*y*z^2-78*x*y*z = 1 →
      x+2*y+22*z-1=0 ∧ 2*(y+9*z)=0 := by
  decide +kernel

private theorem residue (x y z : ℤ) (hn : norm (x,y,z)=1) :
    4 ∣ x+2*y+22*z-1 ∧ 2 ∣ y+9*z := by
  have hm := congrArg (fun t : ℤ => (t : ZMod 4)) hn
  simp only [norm] at hm
  push_cast at hm
  obtain ⟨ht,hy⟩ := residue_four _ _ _ hm
  have hy' : (4:ℤ) ∣ 2*(y+9*z) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
    push_cast
    exact hy
  refine ⟨?_,by omega⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
  push_cast
  exact ht

private def terminal (t y z : ℤ) : Bool :=
  let q := point t y z
  decide (norm q = 1 → height q ≤ height (mul (mul u iv) q) →
    height q ≤ height (mul iu q) → height q ≤ height (mul v q) →
    height q ≤ height (mul u q) → q = one)

-- The height and norm restrictions leave 15 · 11 · 23 triples.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem table :
    ((List.range 15).all fun i => (List.range 11).all fun j => (List.range 23).all fun k =>
      terminal (4*((i:ℤ)-7)+1) (2*((j:ℤ)-5)) ((k:ℤ)-11)) = true := by
  decide +kernel

/-- A strict height descent outside the identity. -/
theorem reduce_unit {q : T} (hn : norm q = 1) :
    q = one ∨ height (mul (mul u iv) q) < height q ∨
      height (mul iu q) < height q ∨ height (mul v q) < height q ∨
      height (mul u q) < height q := by
  by_contra! h
  obtain ⟨hne,ha,hb,hc,hd⟩ := h
  have ht := bounded hn ha hb hc
  obtain ⟨x,y,z⟩ := q
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := residue x y z hn
  let k := -y-8*z
  have hq : point (4*i+1) (2*j) k=(x,y,z) := by
    rw [show 4*i+1=x+2*y+22*z by omega,← hj]
    exact coords _ _ _
  rw [← hq] at hn ht hne ha hb hc hd
  obtain ⟨ht₁,ht₂,ht₃⟩ := squares (4*i+1) (2*j) k
  have bound (x : ℤ) (b : ℕ) (hh : x^2 < ((b:ℤ)+1)^2) :
      -(b:ℤ) ≤ x ∧ x ≤ b := by
    constructor <;> by_contra! h
    · nlinarith only [show x ≤ -((b:ℤ)+1) by omega,hh,show (0:ℤ) ≤ b by positivity]
    · nlinarith only [show x ≥ (b:ℤ)+1 by omega,hh,show (0:ℤ) ≤ b by positivity]
  have h₁ := bound (4*i+1) 30 (by
    norm_num; linarith only [ht,ht₁,sq_nonneg (116*k-11*(4*i+1)),sq_nonneg (11*(2*j)-4*k)])
  have h₂ := bound (2*j) 11 (by
    norm_num; linarith only [ht,ht₂,sq_nonneg (3*(4*i+1)-2*k),sq_nonneg (34*k-12*(2*j))])
  have h₃ := bound k 11 (by
    norm_num; linarith only [ht,ht₃,sq_nonneg (3*(4*i+1)-2*k),sq_nonneg (11*(2*j)-4*k)])
  have h1 := List.all_eq_true.mp table (i+7).toNat (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (j+5).toNat (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 (k+11).toNat (List.mem_range.mpr (by omega))
  rw [show ((i+7).toNat:ℤ)-7=i by omega,show ((j+5).toNat:ℤ)-5=j by omega,
      show ((k+11).toNat:ℤ)-11=k by omega] at h3
  exact hne (of_decide_eq_true h3 hn ha hb hc hd)

end Erdos699I3.Hessian.U1304
