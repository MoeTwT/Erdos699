module

public import Erdos699.CubicU568Sieve
import all Erdos699.CubicU568Sieve

/-!
# Projecting the exponent classes for the dyadic family

The first three exponents have eight possible classes modulo 60480.
They reduce to two small coordinate pairs modulo a common odd modulus.
Modulo 811 a scalar cube root of unity can occur as well.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U568.Projection

open Erdos699I3.Hessian.U568.Sieve

def L : ℕ := 5*11*17*29*41*61*127*379*541*577*631*2521*8641*12097*3457
def M : ℕ := L*811

def seeds : List Box :=
  [(16,5,60474),(30256,5,30234),(45376,5,15114),(15136,5,45354),
    (45367,2,15118),(15127,2,45358),(30247,2,30238),(7,2,60478)]

private def fast (x : Box) : ℕ → ℕ → Box
  | 0, _ => (1,0,0)
  | t+1, n =>
    let z := fast x t (n/2)
    let w := act M z z
    if n%2 = 0 then w else act M w x

private theorem fast_sound (x : T) (t n : ℕ) (h : n < 2^t) :
    Cong M (lift (fast (reduce M x) t n)) (pow x n) := by
  have hm : 0 < M := by decide
  induction t generalizing n with
  | zero =>
    have : n = 0 := by norm_num at h; omega
    subst n
    exact .refl _ _
  | succ t ih =>
    rw [_root_.pow_succ] at h
    have hq := ih (n/2) (by omega)
    let z := fast (reduce M x) t (n/2)
    have hw : Cong M (lift (act M z z)) (pow x (n/2+n/2)) := by
      rw [pow_add]
      exact (act_sound hm z z).trans (hq.mul hq)
    simp only [fast]
    split
    · exact (show pow x (n/2+n/2) = pow x n by congr 1; omega) ▸ hw
    · have hh := (act_sound hm (act M z z) (reduce M x)).trans (hw.mul (reduce_sound hm x))
      rw [← pow_succ,show n/2+n/2+1=n by omega] at hh
      exact hh

private def fp (x : T) (n : ℕ) := lift (fast (reduce M x) 20 n)

private theorem period (x : T) (r : ℕ) (hr : 0 < r ∧ r < 2^20)
    (h : Cong M (fp x r) one) (n : ℕ) :
    Cong M (pow x n) (fp x (n%r)) := by
  have hh : Cong M (pow x r) one := (fast_sound x 20 r hr.2).symm.trans h
  have hp : Cong M (pow x (r*(n/r))) one := by
    rw [pow_mul]
    have h1 : ∀ k : ℕ, pow one k = one := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ,ih,mul_one]
    exact (h1 (n/r)) ▸ hh.pow (n/r)
  have hc := (Cong.refl M (pow x (n%r))).mul hp
  rw [← pow_add,Nat.mod_add_div,mul_one] at hc
  exact hc.trans (fast_sound x 20 (n%r) ((Nat.mod_lt _ hr.1).trans hr.2)).symm

private def liftPoint (t : Box) : T :=
  mul (mul (fp pi t.1) (fp u t.2.1)) (fp v t.2.2)

private def lower : Box := (60480,60480,60480)
private def scale : Box := (6,6,2)

private theorem point_sound (a b c : ℕ) :
    Cong M (mul (mul (pow pi a) (pow u b)) (pow v c))
      (liftPoint (remainder (a,b,c) (refineBox lower scale))) := by
  have hp : Cong M (fp pi 362880) one := by unfold Cong Int.ModEq; decide +kernel
  have hu : Cong M (fp u 362880) one := by unfold Cong Int.ModEq; decide +kernel
  have hv : Cong M (fp v 120960) one := by unfold Cong Int.ModEq; decide +kernel
  exact ((period pi _ (by decide) hp a).mul (period u _ (by decide) hu b)).mul
    (period v _ (by decide) hv c)

private abbrev Pair (t : T) (m : ℕ) (x y : ℤ) : Prop :=
  -t.1 % (m:ℤ) = x % (m:ℤ) ∧ t.2.1 % (m:ℤ) = y % (m:ℤ)

private abbrev Accept (t : T) : Prop :=
  t.2.2 % (M:ℤ) = 0 → Pair t L 63 (-23) ∨
    Pair t L 3 5 ∧ (Pair t 811 3 5 ∨ Pair t 811 (3*130) (5*130) ∨
      Pair t 811 (3*680) (5*680))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 12000 in
private theorem table :
    ((seeds.flatMap (expand lower scale)).all fun t => decide (Accept (liftPoint t))) = true := by
  decide +kernel

private theorem recover {x y : ℤ} {t : T} (hc : Cong M (-x,y,0) t)
    {m : ℕ} (hm : m ∣ M) {X Y : ℤ} (hp : Pair t m X Y) :
    x ≡ X [ZMOD (m:ℤ)] ∧ y ≡ Y [ZMOD (m:ℤ)] := by
  have h := hc.of_dvd hm
  have hx : x ≡ -t.1 [ZMOD (m:ℤ)] := by simpa using h.1.neg
  exact ⟨hx.trans hp.1,h.2.1.trans hp.2⟩

private theorem project {a b c : ℕ} {x y : ℤ}
    (ha : (a%60480,b%60480,c%60480) ∈ seeds)
    (hc : Cong M (-x,y,0) (mul (mul (pow pi a) (pow u b)) (pow v c))) :
    (x ≡ 63 [ZMOD (L:ℤ)] ∧ y ≡ -23 [ZMOD (L:ℤ)]) ∨
    (x ≡ 3 [ZMOD (L:ℤ)] ∧ y ≡ 5 [ZMOD (L:ℤ)]) ∧
      ∃ t : ℤ, (t=1 ∨ t=130 ∨ t=680) ∧ x ≡ 3*t [ZMOD 811] ∧ y ≡ 5*t [ZMOD 811] := by
  let r := remainder (a,b,c) (refineBox lower scale)
  have hmem : r ∈ seeds.flatMap (expand lower scale) := by
    exact List.mem_flatMap.mpr ⟨_,ha,expand_mem (by unfold positive lower; decide)
      (by unfold positive scale; decide) (a,b,c)⟩
  have h : Cong M (-x,y,0) (liftPoint r) := hc.trans (point_sound a b c)
  have h0 : (liftPoint r).2.2 % (M:ℤ) = 0 := by
    have hh := h.2.2.symm.eq
    simpa using hh
  have hr : Accept (liftPoint r) := of_decide_eq_true (List.all_eq_true.mp table r hmem)
  rcases hr h0 with hf | ⟨hf,hs⟩
  · exact .inl (recover h (dvd_mul_right _ _) hf)
  refine .inr ⟨recover h (dvd_mul_right _ _) hf,?_⟩
  have hd : 811 ∣ M := dvd_mul_left _ _
  rcases hs with h1|h1|h1
  · exact ⟨1,by omega,recover h hd h1⟩
  · exact ⟨130,by omega,recover h hd h1⟩
  · exact ⟨680,by omega,recover h hd h1⟩

private theorem lift_square {m : ℕ} {p x y X Y : ℤ} {k : ℕ}
    (hp : 4*(Z x y)^3-27*568*(F x y)^2+12*568*4^k*Z x y=p^2)
    (hx : x ≡ X [ZMOD (m:ℤ)]) (hy : y ≡ Y [ZMOD (m:ℤ)]) :
    p^2 ≡ (4*(Z X Y)^3-27*568*(F X Y)^2)+(12*568*Z X Y)*4^k [ZMOD (m:ℤ)] := by
  rw [← hp,mul_right_comm (12*568:ℤ) (4^k) (Z x y)]
  have hz := Z_cong hx hy
  have hf := F_cong hx hy
  exact (((hz.pow 3).mul_left 4).sub ((hf.pow 2).mul_left _)).add
    ((hz.mul_left _).mul_right _)

/-- The three unit exponents have disappeared. Only the extra dyadic
exponent in the last term of the square condition remains. -/
theorem square_options {a b c k : ℕ} {x y p : ℤ}
    (ha : (a%60480,b%60480,c%60480) ∈ seeds)
    (hc : Cong M (-x,y,0) (mul (mul (pow pi a) (pow u b)) (pow v c)))
    (hp : 4*(Z x y)^3-27*568*(F x y)^2+12*568*4^k*Z x y=p^2) :
    p^2 ≡ 7946500478777316 + 859204512 * (4:ℤ)^k [ZMOD (L:ℤ)] ∨
    (p^2 ≡ 454968900 + 3823776 * (4:ℤ)^k [ZMOD (L:ℤ)] ∧
       ∃ s : ℤ, (s=1 ∨ s=130 ∨ s=680) ∧
        p^2 ≡ 454968900 + 3823776 * s * (4:ℤ)^k [ZMOD 811]) := by
  rcases project ha hc with ⟨hx,hy⟩|⟨⟨hx,hy⟩,t,ht,hx',hy'⟩
  · left
    have h := lift_square hp hx hy
    norm_num [Z,F] at h
    exact h
  right
  constructor
  · have h := lift_square hp hx hy
    norm_num [Z,F] at h
    exact h
  obtain ⟨s,hs,hB⟩ : ∃ s : ℤ, (s=1 ∨ s=130 ∨ s=680) ∧
      12*568*Z (3*t) (5*t) ≡ 3823776*s [ZMOD 811] := by
    rcases ht with rfl|rfl|rfl
    · exact ⟨1,by decide,by decide +kernel⟩
    · exact ⟨680,by decide,by decide +kernel⟩
    · exact ⟨130,by decide,by decide +kernel⟩
  refine ⟨s,hs,?_⟩
  apply (lift_square (m := 811) hp hx' hy').trans
  have hA : 4*(Z (3*t) (5*t))^3-27*568*(F (3*t) (5*t))^2 ≡ 454968900 [ZMOD 811] := by
    rcases ht with rfl|rfl|rfl <;> decide +kernel
  exact hA.add (hB.mul_right _)

end Erdos699I3.Hessian.U568.Projection
