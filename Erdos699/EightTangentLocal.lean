module

public import Erdos699.EightTangentCore
public import Erdos699.EightSepticLocal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Tactic.Ring

/-! # Integral divisibility from a prescribed tangent

Multiply a degree-k layer by d^k, where (d,u) is the direction.
In the variables X and D = dY-uX the coefficient at D^z is the
specified tangent coefficient. A surviving term contains at least
k+z powers of q. Coprimality removes the auxiliary multiplier.
For a partial lift to p^(e+r), only the layers from m-b onward
can cost anything, giving a correction of p^((e-r)*b).
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil
open Finset MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 2600000

private theorem sum_layers (G : Biv) (x y : ℤ) :
    eval ![x,y] G = ∑ k ∈ range (G.totalDegree+1), ∑ i ∈ range (k+1),
      G.coeff (expPair (k-i) i) * x^(k-i) * y^i := by
  let f (d : Exp2) := G.coeff d * x^(d 0) * y^(d 1)
  have he : eval ![x,y] G = ∑ d ∈ indices G.totalDegree, f d := by
    calc
      _ = ∑ d ∈ G.support, f d := by
        conv_lhs => rw [as_sum G, map_sum]
        apply sum_congr rfl
        intro d _
        rw [monomial_fin_two, map_mul, map_mul, eval_C, map_pow, map_pow, eval_X, eval_X]
        rfl
      _ = _ := by
        apply sum_subset (support_le le_rfl)
        intro d _ hd
        unfold f
        rw [notMem_support_iff.mp hd,zero_mul,zero_mul]
  rw [he, sum_sigma']
  symm
  refine sum_bij (fun p _ => expPair (p.1-p.2) p.2) ?_ ?_ ?_ ?_
  · rintro ⟨k,i⟩ h
    simp only [mem_sigma,mem_range] at h
    rw [mem_indices,expPair_zero,expPair_one]
    change k-i+i ≤ G.totalDegree
    omega
  · rintro ⟨k,i⟩ h ⟨l,z⟩ h' heq
    have ha := congrArg (fun d : Exp2 => d 0) heq
    have hb := congrArg (fun d : Exp2 => d 1) heq
    simp only [mem_sigma,mem_range] at h h'
    simp only [expPair_zero,expPair_one] at ha hb
    have hk : k = l := by omega
    have hi : i = z := by omega
    subst l z
    rfl
  · intro d hd
    have h := mem_indices.mp hd
    refine ⟨⟨d 0+d 1,d 1⟩,?_,?_⟩
    · simp only [mem_sigma,mem_range]
      omega
    ext i
    rcases (show i = 0 ∨ i = 1 by revert i; decide) with rfl|rfl <;> simp
  rintro ⟨k,i⟩ _
  simp only [f,expPair_zero,expPair_one]

private theorem expand_term (c d u x y : ℤ) {i k : ℕ} (hi : i ≤ k) :
    d^k * (c*x^(k-i)*y^i) =
      ∑ z ∈ range (k+1), c * (i.choose z : ℤ) * d^(k-i) * u^(i-z) *
        x^(k-z) * (d*y-u*x)^z := by
  calc
    _ = c*d^(k-i)*x^(k-i)*(d*y-u*x+u*x)^i := by
      rw [sub_add_cancel,mul_pow,show d^k = d^(k-i)*d^i by rw [← pow_add,Nat.sub_add_cancel hi]]
      ring
    _ = ∑ z ∈ range (i+1), c * (i.choose z : ℤ) * d^(k-i) * u^(i-z) *
        x^(k-z) * (d*y-u*x)^z := by
      rw [add_pow,Finset.mul_sum]
      apply sum_congr rfl
      intro z hz
      have hz' := mem_range.mp hz
      rw [mul_pow u x,show k-z = k-i+(i-z) by omega,pow_add x]
      ring
    _ = _ := by
      apply sum_subset (range_mono (Nat.succ_le_succ hi))
      intro z _ hz
      have h : i < z := by simp only [mem_range] at hz; omega
      simp only [Nat.choose_eq_zero_of_lt h,Nat.cast_zero,mul_zero,zero_mul]

private theorem scaled_layer (F : Biv) (t s k : ℕ) (v : Dir) (x y : ℤ) :
    (v.1:ℤ)^k * (∑ i ∈ range (k+1), entry F t s k i * x^(k-i) * y^i) =
      ∑ z ∈ range (k+1), tangent F t s k v z * x^(k-z) *
        ((v.1:ℤ)*y-(v.2:ℤ)*x)^z := by
  rw [Finset.mul_sum]
  simp only [tangent,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i hi
  exact expand_term _ _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hi))

private theorem partial_order {e r m k z b : ℕ} (hr : r ≤ e) (hl : m-b ≤ k)
    (hz : z ≤ k) (hm : m ≤ k+z) :
    e*m ≤ e*(k-z) + (e+r)*z + (e-r)*b := by
  calc
    _ = r*m + (e-r)*m := by rw [← Nat.add_mul,Nat.add_sub_of_le hr]
    _ ≤ r*(k+z) + (e-r)*(k+b) := Nat.add_le_add (Nat.mul_le_mul_left _ hm)
      (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by
      have hx := Nat.mul_le_mul_left e hz
      have hy := Nat.mul_le_mul_right k hr
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_sub,Nat.sub_mul]
      omega

private theorem partial_layer {F : Biv} {t s p e r m b : ℕ} {v : Dir} {x y : ℤ}
    (hx : (p:ℤ)^e ∣ x) (hy : (p:ℤ)^e ∣ y) (hr : r ≤ e) (hco : Nat.Coprime v.1 (p^e))
    (hD : (p:ℤ)^(e+r) ∣ (v.1:ℤ)*y-(v.2:ℤ)*x) (hc : contact F t s m v)
    (hlow : ∀ k < m-b, ∀ i ≤ k, entry F t s k i = 0) (k : ℕ) :
    ((p:ℤ)^e)^m ∣ (∑ i ∈ range (k+1), entry F t s k i * x^(k-i) * y^i) *
      ((p:ℤ)^(e-r))^b := by
  rcases le_or_gt m k with hk|hk
  · apply dvd_mul_of_dvd_left
    apply Finset.dvd_sum
    intro i hi
    have hi' := mem_range.mp hi
    rw [mul_assoc]
    apply dvd_mul_of_dvd_right
    apply (pow_dvd_pow ((p:ℤ)^e) (show m ≤ k-i+i by omega)).trans
    rw [pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hx _) (pow_dvd_pow_of_dvd hy _)
  rcases lt_or_ge k (m-b) with hlo|hlo
  · apply dvd_mul_of_dvd_left
    apply Finset.dvd_sum
    intro i hi
    rw [hlow k hlo i (Nat.le_of_lt_succ (mem_range.mp hi)),zero_mul,zero_mul]
    exact dvd_zero _
  have hd : ((p:ℤ)^e)^m ∣ (v.1:ℤ)^k *
      ((∑ i ∈ range (k+1), entry F t s k i * x^(k-i) * y^i) * ((p:ℤ)^(e-r))^b) := by
    rw [← mul_assoc,scaled_layer,Finset.sum_mul]
    apply Finset.dvd_sum
    intro z hz
    have hz' := Nat.le_of_lt_succ (mem_range.mp hz)
    by_cases hl : z < m-k
    · rw [hc k hk z hl,zero_mul,zero_mul,zero_mul]
      exact dvd_zero _
    rw [mul_assoc (tangent F t s k v z),mul_assoc (tangent F t s k v z)]
    apply dvd_mul_of_dvd_right
    rw [← pow_mul (p:ℤ) e m]
    apply (pow_dvd_pow (p:ℤ) (partial_order hr hlo hz' (by omega))).trans
    rw [pow_add,pow_add,pow_mul (p:ℤ) e,pow_mul (p:ℤ) (e+r),pow_mul (p:ℤ) (e-r)]
    exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd hx _) (pow_dvd_pow_of_dvd hD _))
      (dvd_refl _)
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  apply Int.natAbs_dvd_natAbs.mp
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hd' ⊢
  exact (hco.symm.pow m k).dvd_of_dvd_mul_left hd'

/-- If every layer below m-b vanishes, at most b partial gains
are needed for each surviving monomial. -/
theorem eval_partial_at {F : Biv} {n j t s p e r m b : ℕ} {v : Dir}
    (ht : t ≤ n) (hs : s ≤ j) (hx : p^e ∣ n-t) (hy : p^e ∣ j-s)
    (hr : r ≤ e) (hco : Nat.Coprime v.1 (p^e))
    (hD : p^(e+r) ∣ Nat.dist (v.1*(j-s)) (v.2*(n-t))) (hc : contact F t s m v)
    (hlow : ∀ k < m-b, ∀ i ≤ k, entry F t s k i = 0) :
    (p^e)^m ∣ (eval ![(n:ℤ),(j:ℤ)] F).natAbs * (p^(e-r))^b := by
  have hd' : (p:ℤ)^(e+r) ∣ (v.1:ℤ)*((j-s:ℕ):ℤ)-(v.2:ℤ)*((n-t:ℕ):ℤ) := by
    have he (a b : ℕ) : ((a:ℤ)-(b:ℤ)).natAbs = Nat.dist a b := by
      rw [Nat.dist_eq_max_sub_min]
      omega
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_pow,Int.natAbs_natCast,← Nat.cast_mul,← Nat.cast_mul,he]
    exact hD
  have hx' : (p:ℤ)^e ∣ ((n-t:ℕ):ℤ) := by
    rw [← Nat.cast_pow]
    exact Int.natCast_dvd_natCast.mpr hx
  have hy' : (p:ℤ)^e ∣ ((j-s:ℕ):ℤ) := by
    rw [← Nat.cast_pow]
    exact Int.natCast_dvd_natCast.mpr hy
  have hd : ((p:ℤ)^e)^m ∣ eval ![((n-t:ℕ):ℤ),((j-s:ℕ):ℤ)] (shiftAt ![(t:ℤ),(s:ℤ)] F) *
      ((p:ℤ)^(e-r))^b := by
    rw [sum_layers,Finset.sum_mul]
    exact Finset.dvd_sum fun k _ => partial_layer hx' hy' hr hco hd' hc hlow k
  have he : ![((n-t:ℕ):ℤ),((j-s:ℕ):ℤ)] + ![(t:ℤ),(s:ℤ)] = ![(n:ℤ),(j:ℤ)] := by
    funext i
    rcases (show i = 0 ∨ i = 1 by revert i; decide) with rfl|rfl <;> simp <;> omega
  rw [translate_eval,he] at hd
  simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd

theorem eval_partial {F : Biv} {n j t s p e r m : ℕ} {v : Dir}
    (ht : t ≤ n) (hs : s ≤ j) (hx : p^e ∣ n-t) (hy : p^e ∣ j-s)
    (hr : r ≤ e) (hco : Nat.Coprime v.1 (p^e))
    (hD : p^(e+r) ∣ Nat.dist (v.1*(j-s)) (v.2*(n-t))) (hc : contact F t s m v)
    (hlow : ∀ k < m-m/3, ∀ i ≤ k, entry F t s k i = 0) :
    (p^e)^m ∣ (eval ![(n:ℤ),(j:ℤ)] F).natAbs * (p^(e-r))^(m/3) :=
  eval_partial_at ht hs hx hy hr hco hD hc hlow

theorem eval_along {F : Biv} {n j t s q m : ℕ} {v : Dir}
    (ht : t ≤ n) (hs : s ≤ j) (hx : q ∣ n-t) (hy : q ∣ j-s)
    (ha : along n j t s q v) (hc : contact F t s m v) :
    q^m ∣ (eval ![(n:ℤ),(j:ℤ)] F).natAbs := by
  have hd := eval_partial_at (p:=q) (e:=1) (r:=1) (b:=m) ht hs
    (by simpa only [pow_one] using hx) (by simpa only [pow_one] using hy)
    le_rfl (by simpa only [pow_one] using ha.1) ha.2 hc (by intro k hk; omega)
  simpa only [pow_one,Nat.sub_self,pow_zero,one_pow,mul_one] using hd

end Erdos699.Peaks.Eight.Quint.Pencil
