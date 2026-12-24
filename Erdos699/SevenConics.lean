module

public import Erdos699.UnequalTriangle

/-!
# Three conics on the seventh residue triangle

The polynomial in Section 1 of research/SevenSpectral.md can be used on the
full reduced denominator, without assuming a bad triple or an analytic
height inequality. The powers of 4 from the paired sides of the triangle
sharpen the constant in the resulting gcd bound.
-/

@[expose] public section
namespace Erdos699.Seven
open Finset

private def wt : ℕ → ℕ
  | 0 => 12
  | 1 => 10
  | 2 => 8
  | 3 => 4
  | _ => 0

private def side (f : ℕ → ℕ) : ℕ := ∏ h ∈ range 7, f h ^ wt h

private theorem side_dvd {q a : ℕ} {f : ℕ → ℕ} (ha : a < 7) (h : q ∣ f a) :
    q ^ wt a ∣ side f :=
  (pow_dvd_pow_of_dvd h _).trans
    (dvd_prod_of_mem (fun i => f i ^ wt i) (mem_range.mpr ha))

private theorem side_pos {f : ℕ → ℕ} (h : ∀ a < 7, 0 < f a) : 0 < side f :=
  prod_pos (fun a ha => pow_pos (h a (mem_range.mp ha)) _)

private theorem weight : (∑ i ∈ range 7, wt i) = 34 := by decide +kernel

private theorem side_bound {f : ℕ → ℕ} {n : ℕ} (h : ∀ a < 7, f a ≤ n) :
    side f ≤ n ^ 34 := by
  rw [← weight, ← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun a ha => Nat.pow_le_pow_left (h a (mem_range.mp ha)) _)

private theorem pair_bound {x y n : ℕ} (hn : n = x+y) :
    4^34 * (side (x-·) * side (y-·)) ≤ (n^2)^34 := by
  have hxy : 4 * (x*y) ≤ n^2 := by
    rw [hn]
    nlinarith [two_mul_le_add_sq x y]
  unfold side
  rw [← weight, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum,
    ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_le_prod
  intro a _
  rw [← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left ((Nat.mul_le_mul_left 4
    (Nat.mul_le_mul (Nat.sub_le x a) (Nat.sub_le y a))).trans hxy) _

private def lhs (b : Bool) (x y : ℕ) : ℕ :=
  if b then 2*x^2+3*x*y+3*y^2+24 else 2*x^2+x*y+2*y^2+12

private def rhs (b : Bool) (x y : ℕ) : ℕ :=
  if b then 14*x+18*y else 10*x+10*y

private def conic (b : Bool) (x y : ℕ) : ℕ := lhs b x y - rhs b x y

private def hit (b : Bool) (s t : ℕ) : ℕ :=
  if lhs b s t = rhs b s t then 1 else 0

private theorem conic_pos {x y : ℕ} (hx : 7 < x) (hy : 7 < y) (b : Bool) :
    0 < conic b x y := by
  apply Nat.sub_pos_of_lt
  cases b <;> simp only [lhs, rhs, Bool.false_eq_true, ↓reduceIte] <;>
    nlinarith [Nat.mul_le_mul_left x hx, Nat.mul_le_mul_left y hy]

private theorem conic_bound {x y n : ℕ} (hn : n = x+y) (hx : 7 < x) (b : Bool) :
    conic b x y ≤ (if b then 3 else 2) * n^2 := by
  rw [hn]
  cases b <;> simp only [conic, lhs, rhs, Bool.false_eq_true, ↓reduceIte] <;>
    apply Nat.sub_le_iff_le_add.mpr <;> nlinarith

private theorem conic_dvd {q x y s t : ℕ} (hs : s ≡ x [MOD q]) (ht : t ≡ y [MOD q])
    (b : Bool) : q ^ hit b s t ∣ conic b x y := by
  unfold hit
  split
  · rename_i he
    rw [pow_one]
    have hl : lhs b s t ≡ lhs b x y [MOD q] := by
      cases b
      · exact ((((hs.pow 2).mul_left 2).add (hs.mul ht)).add
          ((ht.pow 2).mul_left 2)).add_right 12
      · exact ((((hs.pow 2).mul_left 2).add ((hs.mul_left 3).mul ht)).add
          ((ht.pow 2).mul_left 3)).add_right 24
    have hr : rhs b s t ≡ rhs b x y [MOD q] := by
      cases b
      · exact (hs.mul_left 10).add (ht.mul_left 10)
      · exact (hs.mul_left 14).add (ht.mul_left 18)
    rw [he] at hl
    exact (hr.symm.trans hl).dvd'
  · simp

private def poly (n x y : ℕ) : ℕ :=
  side (x-·) * side (y-·) * side (fun a => n-(6-a)) *
    (conic false x y * conic true x y * conic true y x)

private theorem poly_pos {n x y : ℕ} (hn : n = x+y) (hx : 7 < x) (hy : 7 < y) :
    0 < poly n x y :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (side_pos (by intros; omega))
    (side_pos (by intros; omega))) (side_pos (by intros; omega)))
    (Nat.mul_pos (Nat.mul_pos (conic_pos hx hy _) (conic_pos hx hy _)) (conic_pos hy hx _))

private theorem poly_bound {x y n : ℕ} (hn : n = x+y) (hx : 7 < x) (hy : 7 < y) :
    4^34 * poly n x y ≤ 18*n^108 := by
  have hc : conic false x y * conic true x y * conic true y x ≤
      2*n^2 * (3*n^2) * (3*n^2) :=
    Nat.mul_le_mul (Nat.mul_le_mul (conic_bound hn hx false) (conic_bound hn hx true))
      (conic_bound (by omega : n=y+x) hy true)
  unfold poly
  rw [← mul_assoc (4^34), ← mul_assoc (4^34)]
  refine (Nat.mul_le_mul (Nat.mul_le_mul (pair_bound hn)
    (side_bound (n:=n) (f:=fun a => n-(6-a)) (by intros; omega))) hc).trans_eq ?_
  ring

private theorem table : ∀ s t : Fin 7, s.val+t.val < 7 →
    22 ≤ wt s + wt t + wt (6-(s.val+t.val)) +
      (hit false s t + hit true s t + hit true t s) := by decide +kernel

private theorem labels {n x y q s t : ℕ} (hx : 7 < x) (hy : 7 < y) (hst : s+t < 7)
    (hs : q ∣ x-s) (ht : q ∣ y-t) (hu : q ∣ n-(s+t)) : q^22 ∣ poly n x y := by
  have h := table ⟨s,by omega⟩ ⟨t,by omega⟩ hst
  have hq : q ∣ n-(6-(6-(s+t))) := by rwa [show 6-(6-(s+t))=s+t by omega]
  have hs' := (Nat.modEq_iff_dvd' (by omega : s ≤ x)).mpr hs
  have ht' := (Nat.modEq_iff_dvd' (by omega : t ≤ y)).mpr ht
  refine (pow_dvd_pow q h).trans ?_
  simp only [pow_add]
  exact mul_dvd_mul (mul_dvd_mul
    (mul_dvd_mul (side_dvd (f:=(x-·)) (by omega : s < 7) hs)
      (side_dvd (f:=(y-·)) (by omega : t < 7) ht))
    (side_dvd (f:=fun a => n-(6-a)) (by omega : 6-(s+t) < 7) hq))
    (mul_dvd_mul (mul_dvd_mul (conic_dvd hs' ht' false) (conic_dvd hs' ht' true))
      (conic_dvd ht' hs' true))

private theorem poly_power {n j p e : ℕ} (hp : p.Prime) (hij : 7 < j) (hj : j ≤ n/2)
    (he : e = (n.choose 7).factorization p - (n.choose j).factorization p) :
    (p^e)^22 ∣ poly n j (n-j) := by
  by_cases hz : e = 0
  · simp [hz]
  obtain ⟨s,t,hs,ha,hb,hc⟩ := separated_digits hp (by omega : 7 ≤ n)
    (by omega : j ≤ n) he (by omega)
  exact labels hij (by omega) hs ha hb hc

/-- Both bounds use the full reduced denominator, including the small primes. -/
theorem transfer {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2) :
    let v := n.choose 7 / Nat.gcd (n.choose 7) (n.choose j)
    4^34 * v^22 ≤ 18*n^108 ∧ v ∣ j.choose 7 := by
  have hi0 := Nat.choose_ne_zero (show 7 ≤ n by omega)
  have hj0 := Nat.choose_ne_zero (show j ≤ n by omega)
  have hn : n = j+(n-j) := by omega
  have hy : 7 < n-j := by omega
  have ht := poly_pos hn hij hy
  have hg := Nat.gcd_dvd_left (n.choose 7) (n.choose j)
  have hg0 := Nat.gcd_pos_of_pos_left (n.choose j) (Nat.pos_of_ne_zero hi0)
  have hd := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hg) hg0
  constructor
  · apply le_trans _ (poly_bound hn hij hy)
    apply Nat.mul_le_mul_left
    apply Nat.le_of_dvd ht
    apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ hd.ne') ht.ne').mp
    intro p hp
    apply (hp.pow_dvd_iff_le_factorization ht.ne').mp
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_comm, pow_mul,
      Nat.factorization_div hg, Nat.factorization_gcd hi0 hj0, Finsupp.tsub_apply,
      Finsupp.inf_apply]
    exact poly_power hp hij hj (by omega)
  · apply (Nat.mul_dvd_mul_iff_left hg0).mp
    rw [Nat.mul_div_cancel' hg]
    exact choose_dvd_gcd_mul hij.le

private theorem choose_lower {n : ℕ} (hn : 256 ≤ n) :
    n^7 ≤ 5475 * n.choose 7 := by
  have h := choose_mul_pow_le (i:=7) hn
  have ht : 256^7 ≤ 5475 * (256:ℕ).choose 7 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (by decide : 7 ≤ 256))
  have perm (a b c : ℕ) : a*(b*c) = c*(b*a) := by ac_rfl
  exact (h.trans (Nat.mul_le_mul_left _ ht)).trans_eq (perm _ _ _)

/-- Unconditional growth of the gcd in the seventh column. -/
theorem growth {n j : ℕ} (hn : 256 ≤ n) (hij : 7 < j) (hj : j ≤ n/2) :
    n^23 < 2^105 * (Nat.gcd (n.choose 7) (n.choose j))^11 := by
  let g := Nat.gcd (n.choose 7) (n.choose j)
  have h0 : 0 < n := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.choose_pos (by omega : 7 ≤ n))
  have ha := Nat.mul_le_mul_right (g^22) (transfer hij hj).1
  rw [mul_assoc, ← mul_pow, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at ha
  have hb := Nat.pow_le_pow_left (choose_lower hn) 22
  rw [← pow_mul, mul_pow] at hb
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.lt_of_mul_lt_mul_left (a:=4^34 * n^108)
  change _ < 4^34 * n^108 * (2^105 * g^11)^2
  calc
    _ = 4^34 * n^(7*22) := by ring
    _ ≤ 4^34 * (5475^22 * n.choose 7 ^ 22) := Nat.mul_le_mul_left _ hb
    _ = 5475^22 * (4^34 * n.choose 7 ^ 22) := by ring
    _ ≤ 5475^22 * (18*n^108 * g^22) := Nat.mul_le_mul_left _ ha
    _ = (5475^22 * 18) * (n^108 * g^22) := by ring
    _ < (4^34 * 2^210) * (n^108 * g^22) :=
      Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = 4^34 * n^108 * (2^105 * g^11)^2 := by ring

open Peaks Slots

/-- For a bad triple the three prime-power peaks must meet the same bound. -/
theorem mass_growth {n j : ℕ} (hn : 256 ≤ n) (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j)) :
    n^23 < 2^105 * (mass n 7)^11 :=
  (growth hn hij hj).trans_le (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Edge.gcd_le_mass hij hj hbad) _))

end Erdos699.Seven
