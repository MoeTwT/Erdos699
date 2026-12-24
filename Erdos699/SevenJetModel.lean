module

public import Erdos699.SevenTaylor
import all Erdos699.SevenRamp

/-!
# Products with a residual interpolation polynomial

The fixed factors are the coordinate lines, the diagonal, and the conic
x² + y² − 3(x+y) + 2. The residual polynomial takes its coefficients
in the basis (x−8)^i (y−8)^j. The certificate checks exactly the orders
not already supplied by the fixed factors.
-/

@[expose] public section
namespace Erdos699.Seven.Jet
open Peaks Peaks.Slots Finset

structure Model where
  axis : ℕ → ℕ
  diag : ℕ
  tilt : ℕ
  d : ℕ
  terms : List Term

namespace Model

def total (M : Model) : ℕ :=
  (∑ a ∈ range 7, M.axis a)*2 + M.diag + 2*M.tilt + M.d

def fixed (M : Model) (s t : ℕ) : ℕ :=
  M.axis s + M.axis t + (if s = t then M.diag else 0) +
    (if s^2+t^2+2 = 3*(s+t) then M.tilt else 0)

def check (M : Model) (m : ℕ → ℕ) : Bool :=
  (List.range 7).all fun s => (List.range (7-s)).all fun t =>
    valid M.terms s t (m (s+t) - M.fixed s t)

private def side (M : Model) (x : ℕ) := ∏ a ∈ range 7, (x-a)^M.axis a

private def conic (x y : ℕ) := x^2+y^2+2 - 3*(x+y)

private def aux (M : Model) (x y : ℕ) :=
  M.side x * M.side y * (y-x)^M.diag * conic x y ^ M.tilt * eval M.terms x y

private theorem side_le (M : Model) {x n : ℕ} (hx : x ≤ n) :
    M.side x ≤ n^(∑ a ∈ range 7, M.axis a) := by
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => Nat.pow_le_pow_left (by omega) _)

private theorem side_pos (M : Model) {x : ℕ} (hx : 7 < x) : 0 < M.side x :=
  prod_pos (fun a ha => pow_pos (by have := mem_range.mp ha; omega) _)

private theorem side_dvd (M : Model) {s x q : ℕ} (hs : s < 7) (h : s ≡ x [MOD q]) :
    q^M.axis s ∣ M.side x :=
  (pow_dvd_pow_of_dvd h.dvd' _).trans
    (dvd_prod_of_mem (fun a => (x-a)^M.axis a) (mem_range.mpr hs))

private theorem lower_eval {x y : ℕ} (L : List Term) : eval L 8 8 ≤ eval L x y := by
  induction L with
  | nil => exact le_rfl
  | cons w L ih =>
    simp only [eval,List.map_cons,List.sum_cons] at ih ⊢
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _))) ih

private theorem size {M : Model} {B x y n : ℕ}
    (he : n = x+y) (hx : 7 < x) (hy : x < y) (hd : degree M.terms M.d)
    (hw : weight M.terms ≤ 2^B) (hp : 0 < eval M.terms 8 8) :
    0 < M.aux x y ∧ M.aux x y ≤ 2^B*n^M.total := by
  have hxy : 7 < y := by omega
  have hc : 0 < conic x y := by
    apply Nat.sub_pos_of_lt
    nlinarith [Nat.mul_le_mul_left x hx, Nat.mul_le_mul_left y hxy]
  have hu : conic x y ≤ n^2 := by
    unfold conic
    apply Nat.sub_le_iff_le_add.mpr
    rw [he]
    nlinarith
  have hb : eval M.terms x y ≤ 2^B*n^M.d :=
    (upper hd (by omega) (by omega) (by omega)).trans (Nat.mul_le_mul_right _ hw)
  refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (M.side_pos hx)
    (M.side_pos hxy)) (pow_pos (by omega) _)) (pow_pos hc _))
    (hp.trans_le (lower_eval _)), ?_⟩
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (M.side_le (show x ≤ n by omega)) (M.side_le (show y ≤ n by omega)))
    (Nat.pow_le_pow_left (show y-x ≤ n by omega) M.diag))
    (Nat.pow_le_pow_left hu M.tilt)) hb).trans_eq ?_
  unfold total
  rw [pow_add, pow_add, pow_add, pow_mul n _ 2, pow_mul n 2 M.tilt,
    pow_two (n^(∑ a ∈ range 7, M.axis a))]
  exact (show ∀ a b c d e : ℕ, a*a*b*c*(d*e) = d*(a*a*b*c*e) by intros; ring) _ _ _ _ _

private theorem labels {M : Model} {m : ℕ → ℕ} {x y s t q : ℕ}
    (hd : degree M.terms M.d) (hv : M.check m = true)
    (hx : 7 < x) (hy : 7 < y) (hst : s+t < 7)
    (hs : s ≡ x [MOD q]) (ht : t ≡ y [MOD q]) : q^m (s+t) ∣ M.aux x y := by
  have hl : q^(if s=t then M.diag else 0) ∣ (y-x)^M.diag := by
    split
    · rename_i he
      subst t
      exact pow_dvd_pow_of_dvd (hs.symm.trans ht).dvd' _
    · simp
  have hc : q^(if s^2+t^2+2=3*(s+t) then M.tilt else 0) ∣ conic x y ^ M.tilt := by
    split
    · rename_i he
      have h := ((hs.pow 2).add (ht.pow 2)).add_right 2
      rw [he] at h
      exact pow_dvd_pow_of_dvd (((hs.add ht).mul_left 3).symm.trans h).dvd' _
    · simp
  simp only [check,List.all_eq_true,List.mem_range] at hv
  have hp := divides hd hx hy hs ht (hv s (by omega) t (by omega))
  apply (pow_dvd_pow q (by omega :
    m (s+t) ≤ M.fixed s t + (m (s+t) - M.fixed s t))).trans
  rw [pow_add]
  apply mul_dvd_mul _ hp
  unfold fixed
  rw [pow_add,pow_add,pow_add]
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (M.side_dvd (by omega) hs)
    (M.side_dvd (by omega) ht)) hl) hc

private theorem prime_bound {M : Model} {m : ℕ → ℕ}
    (hdg : degree M.terms M.d) (hc : M.check m = true) (hm : ∀ t : Fin 7, m t ≤ 128)
    {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 7 ≤ q ∧ q ∣ Nat.gcd (n.choose 7) (n.choose j))
    (hF : 0 < M.aux j (n-j)) (p t : ℕ) (hp : p.Prime) (hpi : 7 ≤ p)
    (ht : t < 7) (hd : top n 7 p ∣ n-t) :
    m t * depth n 7 p ≤ (M.aux j (n-j)).factorization p + (7^128 : ℕ).factorization p := by
  let k := depth n 7 p
  change m t * k ≤ _
  by_cases h0 : k = 0
  · simp [h0]
  have hkp : 0 < k := Nat.pos_of_ne_zero h0
  by_cases hq : 7 < p^k
  swap
  · have hl := Nat.le_self_pow hkp.ne' p
    have hp7 : p = 7 := by omega
    have hk1 : k ≤ 1 := (Nat.pow_le_pow_iff_right hp.one_lt).mp (by rw [pow_one]; omega)
    subst p
    rw [Nat.Prime.factorization_pow hp]
    exact (Nat.mul_le_mul (hm ⟨t,ht⟩) hk1).trans (by simp)
  apply le_trans _ (Nat.le_add_right _ _)
  have hr := Erdos699.Seven.residue (by omega : t ≤ n) (by omega : t < p^k) hd
  have hp1 : p ∣ n.choose 7 := E699B3.dvd_choose_of_digit hp (by omega) hkp
    (by rw [hr, Nat.mod_eq_of_lt hq]; exact ht)
  have hs : j % p^k ≤ t := by
    by_contra! h
    have hp2 := E699B3.dvd_choose_of_digit hp (by omega : j ≤ n) hkp (by omega)
    exact hbad ⟨p,hp,hpi,Nat.dvd_gcd hp1 hp2⟩
  have hs' : j%p^k + (n-j)%p^k = t := by
    have he := Nat.add_mod j (n-j) (p^k)
    rw [Nat.add_sub_of_le (by omega : j ≤ n), hr] at he
    by_cases h : j%p^k + (n-j)%p^k < p^k
    · rw [Nat.mod_eq_of_lt h] at he
      exact he.symm
    have hh := Nat.mod_lt (n-j) (by omega : 0 < p^k)
    rw [Nat.mod_eq_sub_mod (by omega : p^k ≤ j%p^k + (n-j)%p^k),
      Nat.mod_eq_of_lt (by omega : j%p^k + (n-j)%p^k - p^k < p^k)] at he
    omega
  apply (hp.pow_dvd_iff_le_factorization hF.ne').mp
  rw [Nat.mul_comm, pow_mul, ← hs']
  exact labels hdg hc hij (by omega) (hs'.trans_lt ht) (Nat.mod_mod _ _) (Nat.mod_mod _ _)

/-- The weighted numerator assembled from the explicit certificate. -/
theorem witness {M : Model} {m : ℕ → ℕ} {D B n j : ℕ}
    (he : M.total = D) (hd : degree M.terms M.d) (hw : weight M.terms ≤ 2^B)
    (hp : 0 < eval M.terms 8 8) (hm : ∀ t : Fin 7, m t ≤ 128)
    (hc : M.check m = true) (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 7 ≤ q ∧ q ∣ Nat.gcd (n.choose 7) (n.choose j))
    (hsep : j < n-j) :
    ∃ F : ℕ, 0 < F ∧ F ≤ 2^B * n^D ∧
      ∀ p t : ℕ, p.Prime → 7 ≤ p → t < 7 → top n 7 p ∣ n-t →
        m t * depth n 7 p ≤ F.factorization p + (7^128 : ℕ).factorization p := by
  obtain ⟨ha,hb⟩ := size (by omega : n = j+(n-j)) hij (by omega) hd hw hp
  rw [he] at hb
  exact ⟨_,ha,hb,prime_bound hd hc hm hij hj hbad ha⟩

end Model
end Erdos699.Seven.Jet
