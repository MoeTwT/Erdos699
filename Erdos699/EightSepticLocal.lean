module

public import Erdos699.EightContact
public import Erdos699.EightEscape
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Translating a local contact equation into an upper bound for one grid gcd -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

theorem jet_dvd {H : Biv} {x y g : ℤ} {r : ℕ} (hx : g ∣ x) (hy : g ∣ y)
    (hh : ∀ d : Exp2, d 0 + d 1 < r → H.coeff d = 0) :
    g^r ∣ eval ![x,y] H := by
  conv_rhs => rw [as_sum H, map_sum]
  apply Finset.dvd_sum
  intro d hd
  have hr : r ≤ d 0 + d 1 := le_of_not_gt fun h => mem_support_iff.mp hd (hh d h)
  rw [monomial_fin_two, map_mul, map_mul, eval_C, map_pow, map_pow, eval_X, eval_X, mul_assoc]
  apply dvd_mul_of_dvd_right
  apply (pow_dvd_pow g hr).trans
  rw [pow_add]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd hx _) (pow_dvd_pow_of_dvd hy _)

theorem translate_eval (p q : Fin 2 → ℤ) (H : Biv) :
    eval q (shiftAt p H) = eval (q+p) H := by
  have he : (eval q).comp (shiftAt p : Biv →+* Biv) = eval (q+p) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change eval q (aeval (fun i => X i + C (p i)) (C z)) = _
      simp
    · intro i
      change eval q (aeval (fun i => X i + C (p i)) (X i)) = _
      simp
  exact DFunLike.congr_fun he H

theorem septic_value {G : Biv} (sg : G.totalDegree ≤ 7)
    (bg : ∀ d, (G.coeff d).natAbs ≤ 2^200000) {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    (eval ![(n:ℤ),(j:ℤ)] G).natAbs ≤ 2^200006 * n^7 := by
  have hc : G.support.card ≤ 36 :=
    (card_le_card (support_le sg)).trans (by rw [indices_card]; decide +kernel)
  conv_lhs => rw [as_sum G, map_sum]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ G.support, (2^200000 * n^7 : ℕ) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm' := mem_indices.mp (support_le sg hm)
      rw [monomial_fin_two, map_mul, map_mul, eval_C, map_pow, map_pow, eval_X, eval_X,
        Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
      change (G.coeff m).natAbs * n^(m 0) * j^(m 1) ≤ _
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul (bg m) ?_
      refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj _)).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right hn hm'
    _ = G.support.card * 2^200000 * n^7 := by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_assoc]
    _ ≤ 2^200006 * n^7 := by
      rw [show 200006 = 6 + 200000 by decide, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hc.trans (by decide)))

private theorem contact_power {a g n μ r : ℕ} (ha : 1 < a) (hn : a^100000000 ≤ n)
    (hr : 0 < r) (hc : 29 ≤ μ*r) (hb : g^r ≤ a^200006*n^7) :
    g^1000000 < n^(242000*μ) := by
  have hn' := (pow_pos (show 0 < a by omega) 100000000).trans_le hn
  have hs : (a^200006)^100 < n := by
    rw [← pow_mul]
    exact (Nat.pow_lt_pow_right ha (by decide : 200006*100 < 100000000)).trans_le hn
  have hh : (a^200006)^1000000 < n^10000 := by
    rw [show 1000000 = 100*10000 by decide,pow_mul]
    exact Nat.pow_lt_pow_left hs (by decide)
  apply (Nat.pow_lt_pow_iff_left (Nat.ne_of_gt hr)).mp
  rw [← pow_mul, Nat.mul_comm 1000000, pow_mul]
  apply (Nat.pow_le_pow_left hb 1000000).trans_lt
  rw [mul_pow]
  refine (Nat.mul_lt_mul_of_pos_right hh (pow_pos (pow_pos hn' 7) 1000000)).trans_le ?_
  rw [← pow_mul, ← pow_add, ← pow_mul, Nat.mul_assoc 242000]
  exact Nat.pow_le_pow_right hn' (by omega)

set_option exponentiation.threshold 100000000 in
theorem local_contact {n j t s μ r : ℕ} {F : Biv} (hn : 2^100000000 ≤ n)
    (hij : 8 < j) (hj : j ≤ n/2) (ht : t < 8) (hs : s ≤ t)
    (ha : Prime F) (sf : Small F) (he : F.totalDegree = 5)
    (hF : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hc : (μ = 1 ∧ r = 29) ∨ (μ = 2 ∧ r = 15) ∨ (μ = 3 ∧ r = 10))
    (hμ : ∃ d ∈ (shiftAt ![(t:ℤ),(s:ℤ)] F).support, d 0 + d 1 ≤ μ) :
    (Nat.gcd (n-t) (j-s))^1000000 < n^(242000*μ) := by
  have hjn : j ≤ n := by clear hn; omega
  have hn0 : 0 < n := by clear hn; omega
  have htn : t ≤ n := by clear hn; omega
  have hsj : s ≤ j := by clear hn; omega
  have hr : 0 < r := by clear hn; omega
  let p := ![(t:ℤ),(s:ℤ)]
  let q := ![((n-t:ℕ):ℤ),((j-s:ℕ):ℤ)]
  have hp : ∀ i, (p i).natAbs ≤ 7 := by
    clear hn
    intro i
    have : i = 0 ∨ i = 1 := by revert i; decide
    rcases this with rfl|rfl <;> simp [p] <;> omega
  have heq : q + p = ![(n:ℤ),(j:ℤ)] := by
    clear hn
    funext i
    have : i = 0 ∨ i = 1 := by revert i; decide
    rcases this with rfl|rfl <;> simp [q,p] <;> omega
  obtain ⟨G,U,hg,sg,bg,off,hjet⟩ := contact_exists sf he p hp hc hμ
  have hne := septic_escape hn ha sf he hg sg bg off hF
  have hdiv := jet_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left (n-t) (j-s)))
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right (n-t) (j-s))) hjet
  change _ ∣ eval q (shiftAt p G + U * shiftAt p F) at hdiv
  rw [map_add, map_mul, translate_eval, translate_eval, heq, hF, mul_zero, add_zero] at hdiv
  have hd := Int.natAbs_dvd_natAbs.mpr hdiv
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hd
  apply contact_power (by decide : 1 < 2) hn (r:=r) hr _ <|
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd).trans (septic_value sg bg hn0 hjn)
  rcases hc with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

end Erdos699.Peaks.Eight.Quint
