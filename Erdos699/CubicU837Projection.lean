module

public import Erdos699.CubicU837Sieve
import all Erdos699.CubicU837Sieve

/-!
# Projection of the four exponent classes for discriminant 837

The 3840th powers of π and both units belong to a single cyclic subgroup
modulo 5 · 97 · 257. Its order divides 86. For each residue triple a
single additional exponent covers all possible lifts.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U837.Projection
open Erdos699I3.Hessian.U837.Sieve

def M : ℕ := 5*97*257
def seeds : List Box :=
  [(9,3832,1276),(1929,1912,3196),(9,3832,3836),(1929,1912,1916)]

private def period : ℕ := 3840
private def order : ℕ := 86
private def iU : ℕ := 58
private def iV : ℕ := 79

private theorem swap (x y z : T) : mul (mul x y) z = mul (mul x z) y := by
  rw [mul_assoc,mul_comm y z,← mul_assoc]

private def red (x : T) : T :=
  (x.1 % (M:ℤ), x.2.1 % (M:ℤ), x.2.2 % (M:ℤ))

private theorem red_cong (x : T) : Cong M (red x) x :=
  ⟨Int.mod_modEq _ _,Int.mod_modEq _ _,Int.mod_modEq _ _⟩

private def fast (x : T) : ℕ → ℕ → T
  | 0, _ => one
  | t+1, n =>
    let z := fast x t (n/2)
    let w := red (mul z z)
    if n%2 = 0 then w else red (mul w x)

private theorem fast_sound (x : T) (t n : ℕ) (h : n < 2^t) :
    Cong M (fast x t n) (pow x n) := by
  induction t generalizing n with
  | zero =>
    have : n = 0 := by norm_num at h; omega
    subst n
    exact .refl _ _
  | succ t ih =>
    rw [_root_.pow_succ] at h
    have hq := ih (n/2) (by omega)
    let z := fast x t (n/2)
    have hw : Cong M (red (mul z z)) (pow x (n/2+n/2)) := by
      rw [pow_add]
      exact (red_cong _).trans (hq.mul hq)
    simp only [fast]
    split
    · exact (show pow x (n/2+n/2) = pow x n by congr 1; omega) ▸ hw
    · have hh := (red_cong _).trans (Cong.mul hw (Cong.refl _ x))
      have hs : mul (pow x (n/2+n/2)) x = pow x (n/2+n/2+1) := by rfl
      rw [hs,show n/2+n/2+1=n by omega] at hh
      exact hh

private def fp (x : T) (n : ℕ) := fast x 16 n
private def gen := fp pi period

private theorem gen_rel :
    Cong M (fp pi period) (fp gen 1) ∧
    Cong M (fp u period) (fp gen iU) ∧
    Cong M (fp v period) (fp gen iV) ∧
    Cong M (fp gen order) one := by
  unfold Cong Int.ModEq
  decide +kernel

private theorem split_power (x : T) (i : ℕ) (hi : i < 2^16)
    (hh : Cong M (fp x period) (fp gen i)) (n : ℕ) :
    Cong M (pow x n)
      (mul (fp x (n%period)) (pow gen (i*(n/period)))) := by
  have hp : 0 < period ∧ period < 2^16 := by decide
  have hbase := (fast_sound x 16 _ hp.2).symm.trans (hh.trans (fast_sound _ 16 _ hi))
  have ht := (fast_sound x 16 _ ((Nat.mod_lt n hp.1).trans hp.2)).symm
  have h := Cong.mul ht (Cong.pow hbase (n/period))
  rw [← pow_mul,← pow_mul,← pow_add,Nat.mod_add_div] at h
  exact h

private theorem gen_power (n : ℕ) :
    Cong M (pow gen n) (fp gen (n%order)) := by
  have ho : 0 < order ∧ order < 2^16 := by decide
  have hbase := (fast_sound gen 16 _ ho.2).symm.trans gen_rel.2.2.2
  have hh := Cong.mul (Cong.refl _ (pow gen (n%order)))
    (Cong.pow hbase (n/order))
  have h1 : ∀ j, pow one j = one := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have he : pow one (j+1) = mul (pow one j) one := by rfl
      rw [he,ih]
      rfl
  rw [← pow_mul,← pow_add,Nat.mod_add_div,h1,mul_one] at hh
  exact hh.trans (fast_sound gen 16 _ ((Nat.mod_lt n ho.1).trans ho.2)).symm

private theorem regroup {a b g : T} {i j : ℕ} :
    mul (mul a (pow g i)) (mul b (pow g j)) =
      mul (mul a b) (pow g (i+j)) := by
  rw [← mul_assoc,swap a (pow g i),mul_assoc,pow_add]

private def pos (t : Box) (i : ℕ) : T :=
  mul (mul (mul (fp pi t.1) (fp u t.2.1)) (fp v t.2.2))
    (fp gen i)

private theorem pos_sound (a b c : ℕ) :
    ∃ i < order, Cong M (mul (mul (pow pi a) (pow u b))
      (pow v c)) (pos (a%period,b%period,c%period) i) := by
  obtain ⟨hp,hu,hv,-⟩ := gen_rel
  have h := Cong.mul (Cong.mul
    (split_power _ _ (by decide) hp a)
    (split_power _ _ (by decide) hu b))
    (split_power _ _ (by decide) hv c)
  rw [regroup,regroup] at h
  exact ⟨_,Nat.mod_lt _ (by decide),h.trans
    (Cong.mul (Cong.refl _ _) (gen_power _))⟩

private abbrev Valid (t : T) : Prop :=
  t.2.2 % (M:ℤ) = 0 →
    (4*(Z (-t.1) t.2.1)^3-27*837*(F (-t.1) t.2.1)^2) % (M:ℤ) = 55481 % (M:ℤ) ∧
    ((12*837*Z (-t.1) t.2.1) % (M:ℤ) = 21828 % (M:ℤ) ∨
      (12*837*Z (-t.1) t.2.1) % (M:ℤ) = 120773 % (M:ℤ))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 12000 in
private theorem table :
    (seeds.all fun t => (List.range order).all fun i => decide (Valid (pos t i))) = true := by
  decide +kernel

/-- The only remaining exponent is the number of factors of four removed
from the discriminant. No bound on this number is needed. -/
theorem square_options {a b c k : ℕ} {x y p : ℤ}
    (ha : (a%3840,b%3840,c%3840) ∈ seeds)
    (hc : Cong M (-x,y,0) (mul (mul (pow pi a) (pow u b)) (pow v c)))
    (hp : 4*(Z x y)^3-27*837*(F x y)^2+12*837*4^k*Z x y=p^2) :
    p^2 ≡ 55481 + 21828 * (4:ℤ)^k [ZMOD (M:ℤ)] ∨
    p^2 ≡ 55481 + 120773 * (4:ℤ)^k [ZMOD (M:ℤ)] := by
  obtain ⟨i,hi,h⟩ := pos_sound a b c
  let q := pos (a%3840,b%3840,c%3840) i
  have hh : Cong M (-x,y,0) q := hc.trans h
  have h0 : q.2.2 % (M:ℤ) = 0 := by simpa using hh.2.2.symm.eq
  have ht : Valid q := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp table _ ha) _ (List.mem_range.mpr hi))
  obtain ⟨hA,hB⟩ := ht h0
  have hx : x ≡ -q.1 [ZMOD (M:ℤ)] := by simpa using hh.1.neg
  have hy : y ≡ q.2.1 [ZMOD (M:ℤ)] := hh.2.1
  have hz := Sieve.Z_cong hx hy
  have hf := Sieve.F_cong hx hy
  have ha' : 4*(Z x y)^3-27*837*(F x y)^2 ≡ 55481 [ZMOD (M:ℤ)] :=
    (((hz.pow 3).mul_left 4).sub ((hf.pow 2).mul_left _)).trans hA
  rw [← hp,mul_right_comm (12*837:ℤ) (4^k) (Z x y)]
  rcases hB with hB|hB
  · exact .inl (ha'.add (((hz.mul_left _).trans hB).mul_right _))
  · exact .inr (ha'.add (((hz.mul_left _).trans hB).mul_right _))

end Erdos699I3.Hessian.U837.Projection
