module

public import Erdos699.EightLiftTwoCenter
import all Erdos699.EightLiftPascal

/-! # Exact tests for every shorter block and every slope

One choice u of the high column digits controls all shorter blocks.
A power p^k divides the central remainder precisely at the two ends
of the split, modulo p^k. For a line of slope b/a through the same
cell the exact test is a*u = b*d modulo p^k.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.LiftDigit
open Aligned PascalBlock Finset

set_option Elab.async false
set_option maxHeartbeats 2500000

variable {n j x y s t p d e r k u : ℕ}

private theorem dist_iff_modEq {a b m : ℕ} :
    m ∣ Nat.dist a b ↔ a ≡ b [MOD m] := by
  rw [Nat.dist_eq_max_sub_min]
  rcases le_total a b with h|h
  · rw [max_eq_right h,min_eq_left h]
    exact (Nat.modEq_iff_dvd' h).symm
  rw [max_eq_left h,min_eq_right h]
  exact ⟨fun hd => ((Nat.modEq_iff_dvd' h).mpr hd).symm, fun he => he.symm.dvd'⟩

theorem direction_iff (hp : 0 < p) (hk : k ≤ r)
    (hx : x ≡ u*p^e [MOD p^(e+r)]) (hy : y ≡ d*p^e [MOD p^(e+r)]) (a b : ℕ) :
    p^(e+k) ∣ Nat.dist (a*x) (b*y) ↔ a*u ≡ b*d [MOD p^k] := by
  have hdiv := pow_dvd_pow p (show e+k ≤ e+r by omega)
  have hi := (hx.mul_left a).of_dvd hdiv
  have hj := (hy.mul_left b).of_dvd hdiv
  rw [← Nat.mul_assoc] at hi hj
  rw [dist_iff_modEq]
  have hc : (a*u*p^e ≡ b*d*p^e [MOD p^(e+k)]) ↔ a*u ≡ b*d [MOD p^k] := by
    rw [pow_add,Nat.mul_comm (p^e) (p^k)]
    exact Nat.ModEq.mul_right_cancel_iff' (pow_pos hp e).ne'
  exact ⟨fun h => hc.mp (hi.symm.trans (h.trans hj)),
    fun h => hi.trans ((hc.mpr h).trans hj.symm)⟩

private theorem axis_iff (hx : 8 < x) (hxn : x ≤ n) (hp : p.Prime) (hp8 : 8 < p)
    (ht : t < 8) (he : 0 < e) (hn : (n-t).factorization p = e)
    (hs : s ≤ t) (hs4 : s < 4) (hxs : p^e ∣ x-s) :
    p^k ∣ axisRest n x 4 ↔ p^(e+k) ∣ x-s := by
  have hpn : p ∣ n-t := by
    apply (dvd_pow_self p he.ne').trans
    rw [← hn]
    exact Nat.ordProj_dvd _ _
  have hpart := part_order hx hxn ht hs hp hp8 hpn (by rw [hn]; exact hxs)
  have hpos : 0 < (x-s) / part n x s :=
    Nat.div_pos (Nat.le_of_dvd (by omega : 0 < x-s) (part_dvd n x s)) (part_pos (by omega))
  have hz : x-s ≠ 0 := by omega
  have hf : p^k ∣ (x-s)/part n x s ↔ p^(e+k) ∣ x-s := by
    have h := (hp.pow_dvd_iff_le_factorization hz).mp hxs
    rw [hp.pow_dvd_iff_le_factorization hpos.ne',hp.pow_dvd_iff_le_factorization hz,
      Nat.factorization_div (part_dvd n x s),Finsupp.tsub_apply,hpart,hn]
    omega
  rw [← hf,axisRest,← mul_prod_erase _ _ (mem_range.mpr hs4)]
  have hc : p.Coprime (∏ a ∈ (range 4).erase s, (x-a)/part n x a) := by
    apply Nat.Coprime.prod_right
    intro a ha
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    have ha4 := mem_range.mp ha
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hxa : p ∣ x-a := h.trans (Nat.div_dvd_of_dvd (part_dvd n x a))
    have hxs' := (dvd_pow_self p he.ne').trans hxs
    rcases lt_or_gt_of_ne hne with h'|h'
    · have := Nat.le_of_dvd (by omega : 0 < x-a-(x-s)) (Nat.dvd_sub hxa hxs')
      omega
    have := Nat.le_of_dvd (by omega : 0 < x-s-(x-a)) (Nat.dvd_sub hxs' hxa)
    omega
  exact ⟨(hc.pow_left k).dvd_of_dvd_mul_right,fun h => dvd_mul_of_dvd_left h _⟩

private theorem single_iff (hx : 8 < x) (hxn : x ≤ n) (hp : p.Prime) (hp8 : 8 < p)
    (ht : t < 8) (he : 0 < e) (hn : (n-t).factorization p = e)
    (hs : s ≤ t) (hs4 : s < 4) (hxs : x-s ≡ u*p^e [MOD p^(e+r)]) (hk : k ≤ r) :
    p^k ∣ axisRest n x 4 ↔ p^k ∣ u := by
  have hd : p^e ∣ x-s := (hxs.dvd_iff
    (pow_dvd_pow p (by omega : e ≤ e+r))).mpr (dvd_mul_left _ _)
  rw [axis_iff hx hxn hp hp8 ht he hn hs hs4 hd,
    hxs.dvd_iff (pow_dvd_pow p (by omega : e+k ≤ e+r)),pow_add,Nat.mul_comm u]
  exact Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)

private theorem ends_iff {A B : ℕ} (hp : p.Prime) (hr : 0 < r) (hk : k ≤ r) (hu : u ≤ d)
    (hunit : ¬p ∣ d) (ha : ∀ l ≤ r, p^l ∣ A ↔ p^l ∣ u)
    (hb : ∀ l ≤ r, p^l ∣ B ↔ p^l ∣ d-u) :
    p^k ∣ A*B ↔ p^k ∣ u ∨ p^k ∣ d-u := by
  rw [← ha k hk,← hb k hk]
  refine ⟨fun h => ?_,fun h => h.elim (fun h => dvd_mul_of_dvd_left h _)
    (fun h => dvd_mul_of_dvd_right h _)⟩
  by_cases hx : p ∣ A
  · have hy : ¬p ∣ B := by
      intro hy
      have hx' := ha 1 hr
      have hy' := hb 1 hr
      rw [pow_one] at hx' hy'
      have hadd := dvd_add (hx'.mp hx) (hy'.mp hy)
      rw [Nat.add_sub_of_le hu] at hadd
      exact hunit hadd
    exact Or.inl (((hp.coprime_iff_not_dvd.mpr hy).pow_left k).dvd_of_dvd_mul_right h)
  exact Or.inr (((hp.coprime_iff_not_dvd.mpr hx).pow_left k).dvd_of_dvd_mul_left h)

theorem block_profile (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p.Prime) (hp8 : 8 < p) (ht : t < 8) (he : 0 < e) (hr : 0 < r)
    (hd : n % p^(e+r) = d*p^e+t) (hunit : ¬p ∣ d)
    (hs4 : j % p^e < 4) (hu4 : t-j%p^e < 4) :
    ∃ s u : ℕ, j % p^e = s ∧ s ≤ t ∧ u ≤ d ∧ ∀ k ≤ r,
      (p^k ∣ rest8 n j 4 ↔ p^k ∣ u ∨ p^k ∣ d-u) ∧
      (∀ a b : ℕ, p^(e+k) ∣ Nat.dist (a*(j-s)) (b*(n-t)) ↔ a*u ≡ b*d [MOD p^k]) := by
  obtain ⟨s,u,hs,hle,hu,hx,hy⟩ := block_split hij hj hbad hp hp8 ht he hd
  rw [hs] at hs4 hu4
  have hn := block_order hp (by omega : t < n) hr hd hunit
  have hsum := hx.add hy
  rw [show j-s+(n-j-(t-s)) = n-t by omega, ← Nat.add_mul, Nat.add_sub_of_le hu] at hsum
  refine ⟨s,u,hs,hle,hu,fun k hk => ⟨?_,direction_iff hp.pos hk hx hsum⟩⟩
  exact ends_iff hp hr hk hu hunit
    (fun _ hl => single_iff hij (by omega) hp hp8 ht he hn hle hs4 hx hl)
    (fun _ hl => single_iff (by omega : 8 < n-j) (Nat.sub_le _ _) hp hp8 ht he hn
      (Nat.sub_le _ _) hu4 hy hl)

end Erdos699.Peaks.Eight.LiftDigit
