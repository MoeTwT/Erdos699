module

public import Erdos699.CubicU961Sieve
import all Erdos699.CubicU961Sieve

/-!
# Projection in the cubic order of discriminant 961

Modulo 163 only two of the six exponent classes can have zero last
coordinate. Two further period checks recover the first two coordinates
in a much larger modulus without multiplying all the lifting factors.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U961.Projection

open Erdos699I3.Hessian.U961.Sieve

def L₀ : ℕ := 29*61*97*109*271*281*337*433*2017*449*8641
def L : ℕ := L₀*151
def M : ℕ := L*163

def seeds : List Box :=
  [(10,2,30237),(10,10082,20157),(10,20162,10077),
    (6,1,30239),(6,10081,20159),(6,20161,10079)]

private def kept : List Box := [(10,2,30237),(6,1,30239)]
private def lower : Box := (15120,30240,30240)

section
variable (m : ℕ)

private def fast (x : Box) : ℕ → ℕ → Box
  | 0, _ => (1,0,0)
  | t+1, n =>
    let z := fast x t (n/2)
    let w := act m z z
    if n%2 = 0 then w else act m w x

private theorem fast_sound (hm : 0 < m) (x : T) (t n : ℕ) (h : n < 2^t) :
    Cong m (lift (fast m (reduce m x) t n)) (pow x n) := by
  induction t generalizing n with
  | zero =>
    have : n = 0 := by norm_num at h; omega
    subst n
    exact .refl _ _
  | succ t ih =>
    rw [_root_.pow_succ] at h
    have hq := ih (n/2) (by omega)
    let z := fast m (reduce m x) t (n/2)
    have hw : Cong m (lift (act m z z)) (pow x (n/2+n/2)) := by
      rw [pow_add]
      exact (act_sound hm z z).trans (hq.mul hq)
    simp only [fast]
    split
    · exact (show pow x (n/2+n/2) = pow x n by congr 1; omega) ▸ hw
    · have hh := (act_sound hm (act m z z) (reduce m x)).trans (hw.mul (reduce_sound hm x))
      rw [← pow_succ,show n/2+n/2+1=n by omega] at hh
      exact hh

private def fp (x : T) (n : ℕ) := lift (fast m (reduce m x) 20 n)

private theorem period (hm : 0 < m) (x : T) (r : ℕ) (hr : 0 < r ∧ r < 2^20)
    (h : Cong m (fp m x r) one) (n : ℕ) :
    Cong m (pow x n) (fp m x (n%r)) := by
  have hh : Cong m (pow x r) one := (fast_sound m hm x 20 r hr.2).symm.trans h
  have hp : Cong m (pow x (r*(n/r))) one := by
    rw [pow_mul]
    have h1 : ∀ k : ℕ, pow one k = one := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ,ih,mul_one]
    exact (h1 (n/r)) ▸ hh.pow (n/r)
  have hc := (Cong.refl m (pow x (n%r))).mul hp
  rw [← pow_add,Nat.mod_add_div,mul_one] at hc
  exact hc.trans (fast_sound m hm x 20 (n%r) ((Nat.mod_lt _ hr.1).trans hr.2)).symm

private def liftPoint (t : Box) : T :=
  mul (mul (fp m pi t.1) (fp m u t.2.1)) (fp m v t.2.2)

private abbrev Valid (k : Box) : Prop :=
  let r := refineBox lower k
  0 < m ∧ m ∣ M ∧ positive k ∧
  (0 < r.1 ∧ r.1 < 2^20) ∧ (0 < r.2.1 ∧ r.2.1 < 2^20) ∧
  (0 < r.2.2 ∧ r.2.2 < 2^20) ∧ Cong m (fp m pi r.1) one ∧
  Cong m (fp m u r.2.1) one ∧ Cong m (fp m v r.2.2) one

private def target (t : Box) : ℤ × ℤ :=
  if t.1=10 then (11,-5) else (-7,9)

private abbrev Pass (t : Box) (x y : ℤ) : Prop :=
  if m=163 then t ∈ kept else
    x % (m:ℤ) = (target t).1 % (m:ℤ) ∧ y % (m:ℤ) = (target t).2 % (m:ℤ)

private def table (k : Box) (ts : List Box) : Bool :=
  ts.all fun t => (expand lower k t).all fun z =>
    let q := liftPoint m z
    decide (q.2.2 % (m:ℤ) = 0 → Pass m t (-q.1) q.2.1)

private theorem scan (k : Box) (ts : List Box) (hv : Valid m k) (ht : table m k ts = true)
    {a b c : ℕ} {x y : ℤ}
    (ha : (a%15120,b%30240,c%30240) ∈ ts)
    (hc : Cong M (-x,y,0) (mul (mul (pow pi a) (pow u b)) (pow v c))) :
    Pass m (a%15120,b%30240,c%30240) x y := by
  obtain ⟨hm,hd,hk,ha',hb',hc',hp,hu,hv⟩ := hv
  let z := remainder (a,b,c) (refineBox lower k)
  let t : Box := (a%15120,b%30240,c%30240)
  have hz : z ∈ expand lower k t := expand_mem (by unfold positive lower; decide) hk (a,b,c)
  have h : Cong m (-x,y,0) (liftPoint m z) :=
    (hc.of_dvd hd).trans (((period m hm pi _ ha' hp a).mul
      (period m hm u _ hb' hu b)).mul (period m hm v _ hc' hv c))
  let q := liftPoint m z
  have h0 : q.2.2 % (m:ℤ) = 0 := by simpa using h.2.2.symm.eq
  have hs : q.2.2 % (m:ℤ) = 0 → Pass m t (-q.1) q.2.1 :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ht t ha) z hz)
  have hh := hs h0
  change Pass m t x y
  by_cases he : m=163
  · simpa only [Pass,ite_eq_left he] using hh
  simp only [Pass,ite_eq_right he] at hh ⊢
  have hx : x ≡ -q.1 [ZMOD (m:ℤ)] := by simpa using h.1.neg
  exact ⟨hx.eq.trans hh.1,h.2.1.eq.trans hh.2⟩

end

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 12000 in
private theorem valid₁ : Valid 163 (6,3,3) ∧ table 163 (6,3,3) seeds = true := by
  unfold Valid positive Cong Int.ModEq
  decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 12000 in
private theorem valid₂ : Valid L₀ (4,2,2) ∧ table L₀ (4,2,2) kept = true := by
  unfold Valid positive Cong Int.ModEq
  decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 12000 in
private theorem valid₃ : Valid 151 (5,5,5) ∧ table 151 (5,5,5) kept = true := by
  unfold Valid positive Cong Int.ModEq
  decide +kernel

private theorem combine {x X : ℤ} (ha : x % (L₀:ℤ) = X % (L₀:ℤ))
    (hb : x % 151 = X % 151) : x ≡ X [ZMOD (L:ℤ)] := by
  unfold L
  rw [Nat.cast_mul]
  exact (Int.modEq_and_modEq_iff_modEq_mul (by decide)).mp ⟨ha,hb⟩

private theorem project {a b c : ℕ} {x y : ℤ}
    (ha : (a%15120,b%30240,c%30240) ∈ seeds)
    (hc : Cong M (-x,y,0) (mul (mul (pow pi a) (pow u b)) (pow v c))) :
    (x ≡ 11 [ZMOD (L:ℤ)] ∧ y ≡ -5 [ZMOD (L:ℤ)]) ∨
    (x ≡ -7 [ZMOD (L:ℤ)] ∧ y ≡ 9 [ZMOD (L:ℤ)]) := by
  have ht : (a%15120,b%30240,c%30240) ∈ kept :=
    scan _ _ _ valid₁.1 valid₁.2 ha hc
  have h₁ := scan _ _ _ valid₂.1 valid₂.2 ht hc
  have h₂ := scan _ _ _ valid₃.1 valid₃.2 ht hc
  simp only [Pass,ite_eq_right (by decide : L₀ ≠ 163),ite_eq_right (by decide : (151:ℕ) ≠ 163)] at h₁ h₂
  have hx := combine h₁.1 h₂.1
  have hy := combine h₁.2 h₂.2
  by_cases he : a%15120=10
  · left; simpa only [target,ite_eq_left he] using And.intro hx hy
  · right; simpa only [target,ite_eq_right he] using And.intro hx hy

private theorem lift_square {m : ℕ} {p x y X Y : ℤ} {k : ℕ}
    (hp : 4*(Z x y)^3-27*961*(F x y)^2+12*961*4^k*Z x y=p^2)
    (hx : x ≡ X [ZMOD (m:ℤ)]) (hy : y ≡ Y [ZMOD (m:ℤ)]) :
    p^2 ≡ (4*(Z X Y)^3-27*961*(F X Y)^2)+(12*961*Z X Y)*4^k [ZMOD (m:ℤ)] := by
  rw [← hp,mul_right_comm (12*961:ℤ) (4^k) (Z x y)]
  have hz := Z_cong hx hy
  have hf := F_cong hx hy
  exact (((hz.pow 3).mul_left 4).sub ((hf.pow 2).mul_left _)).add
    ((hz.mul_left _).mul_right _)

/-- Only the exponent of four is still needed for the square test. -/
theorem square_options {a b c k : ℕ} {x y p : ℤ}
    (ha : (a%15120,b%30240,c%30240) ∈ seeds)
    (hc : Cong M (-x,y,0) (mul (mul (pow pi a) (pow u b)) (pow v c)))
    (hp : 4*(Z x y)^3-27*961*(F x y)^2+12*961*4^k*Z x y=p^2) :
    p^2 ≡ 54142774596 + 39681612*(4:ℤ)^k [ZMOD (L:ℤ)] ∨
    p^2 ≡ 1795283773924 + 88300524*(4:ℤ)^k [ZMOD (L:ℤ)] := by
  rcases project ha hc with ⟨hx,hy⟩|⟨hx,hy⟩
  · left
    have h := lift_square hp hx hy
    norm_num [Z,F] at h
    exact h
  · right
    have h := lift_square hp hx hy
    norm_num [Z,F] at h
    exact h

end Erdos699I3.Hessian.U961.Projection
