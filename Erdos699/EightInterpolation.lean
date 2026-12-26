module

public import Erdos699.Triangle
public import Erdos699.EightRamp
public import Erdos699.NineJet
import all Erdos699.NineJet
import all Erdos699.FourteenJet
import all Erdos699.SevenJetPack
import all Erdos699.SevenJetModel

/-!
# A uniform lower bound from the reduced denominator

The missing multiplicity at a position t is supplied by a power of n-t.
This allows the full reduced denominator to be used, including its parts
at 2, 3, 5 and 7. The resulting bound needs no exceptional-pair assumption.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Finset

private theorem full_power {n j F U : ℕ} {m : ℕ → ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hf : 0 < F) (hv : Covers j (n-j) F m) :
    (n.choose 8 / Nat.gcd (n.choose 8) (n.choose j))^U ∣
      F * block n (fun t => U-m t) := by
  have hi0 := Nat.choose_ne_zero (by omega : 8 ≤ n)
  have hj0 := Nat.choose_ne_zero (by omega : j ≤ n)
  have hg := Nat.gcd_dvd_left (n.choose 8) (n.choose j)
  have hd := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hg)
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hi0))
  have hout := Nat.mul_pos hf (block_pos (by omega : 8 ≤ n) (fun t => U-m t))
  apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ hd.ne') hout.ne').mp
  intro p hp
  apply (hp.pow_dvd_iff_le_factorization hout.ne').mp
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul, mul_comm, pow_mul,
    Nat.factorization_div hg, Nat.factorization_gcd hi0 hj0, Finsupp.tsub_apply,
    Finsupp.inf_apply, show ∀ a b : ℕ, a - min a b = a-b by intros; omega]
  let e := (n.choose 8).factorization p - (n.choose j).factorization p
  change (p^e)^U ∣ _
  by_cases h : e = 0
  · simp [h]
  obtain ⟨s,t,hst,hs,ht,hn⟩ := separated_digits_shift
    (by simp : p^0 ∣ 8) hp (by omega : 8 ≤ n) (by omega : j ≤ n)
    (show e = _ from rfl) (Nat.pos_of_ne_zero h)
  rw [zero_add] at hs ht hn
  have hdiv := hv s t (p^e) hst ((Nat.modEq_iff_dvd' (by omega : s ≤ j)).mpr hs)
    ((Nat.modEq_iff_dvd' (by omega : t ≤ n-j)).mpr ht)
  apply (pow_dvd_pow (p^e) (show U ≤ m (s+t) + (U-m (s+t)) by omega)).trans
  rw [pow_add]
  exact mul_dvd_mul hdiv (block_dvd hst
    ((Nat.modEq_iff_dvd' (by omega : s+t ≤ n)).mpr hn) (fun k => U-m k))

theorem full_bound {n j F U D V E B C : ℕ} {m : ℕ → ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hf : 0 < F) (hv : Covers j (n-j) F m) (hb : F ≤ 2^B * n^D)
    (hw : ∑ t ∈ range 8, (U-m t) = V) (he : E+(D+V) = 8*U)
    (hc : (2^8*(8 : ℕ).factorial)^U * 2^B ≤ 2^C) :
    n^E ≤ 2^C * (Nat.gcd (n.choose 8) (n.choose j))^U := by
  let g := Nat.gcd (n.choose 8) (n.choose j)
  have h8 : n^8 ≤ 2^8*(8 : ℕ).factorial * n.choose 8 := calc
    _ ≤ (2*(n+1-8))^8 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      apply Nat.mul_le_mul_left
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.pow_sub_le_descFactorial n 8
  have hq := Nat.le_of_dvd (Nat.mul_pos hf
    (block_pos (by omega : 8 ≤ n) (fun t => U-m t))) (full_power (U := U) hij hj hf hv)
  have hs := hq.trans (Nat.mul_le_mul hb (block_upper le_rfl hw))
  have heq : n.choose 8 = n.choose 8 / g * g :=
    (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < n) (D+V))
  calc
    _ = (n^8)^U := by rw [← pow_add, he, pow_mul]
    _ ≤ (2^8*(8 : ℕ).factorial * n.choose 8)^U := Nat.pow_le_pow_left h8 _
    _ = (2^8*(8 : ℕ).factorial)^U * ((n.choose 8 / g)^U * g^U) := by
      rw [← mul_pow, ← heq, mul_pow]
    _ ≤ (2^8*(8 : ℕ).factorial)^U * (2^B * n^D * n^V * g^U) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs)
    _ = (2^8*(8 : ℕ).factorial)^U * 2^B * g^U * n^(D+V) := by rw [pow_add]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)

namespace Interpolation
open Erdos699.Seven Erdos699.Seven.Jet Erdos699.Seven.Jet.Pack
open Fourteen.Interpolation Nine.Interpolation

theorem witness {n j D B A h : ℕ} {axis m : ℕ → ℕ} {L : List (List ℕ)}
    (hij : 8 < j) (hj : j ≤ n/2)
    (ha : ∑ s ∈ range 8, axis s = A)
    (hf : fits D L = true) (hw : Nine.Interpolation.total L ≤ 2^B)
    (hp : 0 < ((L.headD []).headD 0))
    (hh : 4 ≤ h) (hb : 2^B * 14^D < 2^h)
    (hr : ∀ s : ℕ, s < 8 → row L h m axis s = true) :
    ∃ F : ℕ, 0 < F ∧ F ≤ 2^B * n^(A+A+D) ∧ Covers j (n-j) F m := by
  have hdegree := Nine.Interpolation.fitsDegree hf
  have hweight : weight (terms L) ≤ 2^B := (Nine.Interpolation.sumWeight L).trans_le hw
  have hpos : 0 < horner L 0 0 := hp.trans_le (Nine.Interpolation.head_le_horner _ _ _)
  have hjets (s t : ℕ) (hst : s+t < 8) :
      Valid (terms L) s t (m (s+t) - (axis s + axis t)) := by
    have hs := hr s (by omega)
    simp only [row, List.all_eq_true, List.mem_range] at hs
    have hu := hs t (by omega)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hu
    rcases hu with hz | hz
    · rw [hz]
      exact valid_zero _ _ _
    exact Nine.Interpolation.valid_dense hdegree ((Nat.mul_le_mul_right _ hweight).trans_lt hb) (by omega) hh hz
  let x := j
  let y := n-j
  have hx : 8 < x := hij
  have hxy : x ≤ y := by unfold x y; omega
  have hy : y ≤ n := Nat.sub_le n j
  let F := block x axis * block y axis * eval (terms L) x (y-x+8)
  have hF : 0 < F := by
    rw [horner_eval] at hpos
    exact Nat.mul_pos (Nat.mul_pos (block_pos (by omega) _) (block_pos (by omega) _))
      (hpos.trans_le (Model.lower_eval _))
  have hbound : F ≤ 2^B * n^(A+A+D) := by
    have hl := upper hdegree (by omega : x ≤ n) (by omega : y-x+8 ≤ n) (by omega)
    have hu := hl.trans (Nat.mul_le_mul_right _ hweight)
    apply (Nat.mul_le_mul (Nat.mul_le_mul (block_upper (by omega : x ≤ n) ha)
      (block_upper hy ha)) hu).trans_eq
    rw [pow_add, pow_add]
    exact (show ∀ a b c : ℕ, a*a*(b*c) = b*(a*a*c) by intros; ring) _ _ _
  refine ⟨F,hF,hbound,?_⟩
  intro s t q hst hs ht'
  have hu := divides hdegree (by omega : 8 ≤ x) hxy hs ht' (hjets s t hst)
  apply (pow_dvd_pow q (by omega : m (s+t) ≤ axis s + axis t +
    (m (s+t) - (axis s + axis t)))).trans
  rw [pow_add, pow_add]
  exact mul_dvd_mul (mul_dvd_mul (block_dvd (by omega) hs axis)
    (block_dvd (by omega) ht' axis)) hu

end Interpolation
end Erdos699.Peaks.Eight
