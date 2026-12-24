module

public import Erdos699.SevenJetModel
import all Erdos699.SevenJetModel
import all Erdos699.SevenRamp

/-!
# Positive interpolation in the coordinates x−8 and y−x

Write x = j and y = n−j. The shifted second input y−x+8 lies in [8,n].
At a grid point (s,t) it is congruent to t+8−s. These coordinates
allow positive coefficients on the whole range 8 ≤ x ≤ y.
-/

@[expose] public section
namespace Erdos699.Seven.Jet.Skew
open Peaks Peaks.Slots Finset

def check (M : Model) (m : ℕ → ℕ) : Bool :=
  (List.range 7).all fun s => (List.range (7-s)).all fun t =>
    valid M.terms s (t+8-s) (m (s+t) - M.fixed s t)

private noncomputable def aux (M : Model) (x y : ℕ) :=
  M.side x * M.side y * (y-x)^M.diag * Model.conic x y ^ M.tilt *
    eval M.terms x (y+8-x)

private theorem size {M : Model} {B x y n : ℕ}
    (he : n = x+y) (hx : 7 < x) (hy : x ≤ y)
    (hsep : x < y ∨ M.diag = 0) (hd : degree M.terms M.d)
    (hw : weight M.terms ≤ 2^B) (hp : 0 < eval M.terms 8 8) :
    0 < aux M x y ∧ aux M x y ≤ 2^B*n^M.total := by
  have hxy : 7 < y := by omega
  have hc : 0 < Model.conic x y := by
    apply Nat.sub_pos_of_lt
    nlinarith [Nat.mul_le_mul_left x hx, Nat.mul_le_mul_left y hxy]
  have hu : Model.conic x y ≤ n^2 := by
    unfold Model.conic
    apply Nat.sub_le_iff_le_add.mpr
    rw [he]
    nlinarith
  have hdiag : 0 < (y-x)^M.diag := by
    rcases hsep with h | h
    · exact pow_pos (by omega) _
    · rw [h, pow_zero]; exact Nat.zero_lt_one
  have hb : eval M.terms x (y+8-x) ≤ 2^B*n^M.d :=
    (upper hd (by omega) (by omega) (by omega)).trans (Nat.mul_le_mul_right _ hw)
  refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (M.side_pos hx)
    (M.side_pos hxy)) hdiag) (pow_pos hc _))
    (hp.trans_le (Model.lower_eval _)), ?_⟩
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (M.side_le (show x ≤ n by omega)) (M.side_le (show y ≤ n by omega)))
    (Nat.pow_le_pow_left (show y-x ≤ n by omega) M.diag))
    (Nat.pow_le_pow_left hu M.tilt)) hb).trans_eq ?_
  unfold Model.total
  rw [pow_add, pow_add, pow_add, pow_mul n _ 2, pow_mul n 2 M.tilt,
    pow_two (n^(∑ a ∈ range 7, M.axis a))]
  exact (show ∀ a b c d e : ℕ, a*a*b*c*(d*e) = d*(a*a*b*c*e) by intros; ring) _ _ _ _ _

private theorem labels {M : Model} {m : ℕ → ℕ} {x y s t q : ℕ}
    (hd : degree M.terms M.d) (hv : check M m = true)
    (hx : 7 < x) (hy : x ≤ y) (hst : s+t < 7)
    (hs : s ≡ x [MOD q]) (ht : t ≡ y [MOD q]) : q^m (s+t) ∣ aux M x y := by
  have hl : q^(if s=t then M.diag else 0) ∣ (y-x)^M.diag := by
    split
    · rename_i he
      subst t
      exact pow_dvd_pow_of_dvd (hs.symm.trans ht).dvd' _
    · simp
  have hc : q^(if s^2+t^2+2=3*(s+t) then M.tilt else 0) ∣ Model.conic x y ^ M.tilt := by
    split
    · rename_i he
      have h := ((hs.pow 2).add (ht.pow 2)).add_right 2
      rw [he] at h
      exact pow_dvd_pow_of_dvd (((hs.add ht).mul_left 3).symm.trans h).dvd' _
    · simp
  simp only [check,List.all_eq_true,List.mem_range] at hv
  have ht' : t+8-s ≡ y+8-x [MOD q] := by
    apply hs.add_left_cancel
    rw [Nat.add_sub_of_le (by omega : s ≤ t+8), Nat.add_sub_of_le (by omega : x ≤ y+8)]
    exact ht.add_right 8
  have hp := divides hd hx (by omega : 8 ≤ y+8-x) hs ht' (hv s (by omega) t (by omega))
  apply (pow_dvd_pow q (by omega :
    m (s+t) ≤ M.fixed s t + (m (s+t) - M.fixed s t))).trans
  rw [pow_add]
  apply mul_dvd_mul _ hp
  unfold Model.fixed
  rw [pow_add,pow_add,pow_add]
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (M.side_dvd (by omega) hs)
    (M.side_dvd (by omega) ht)) hl) hc

private theorem prime_bound {M : Model} {m : ℕ → ℕ}
    (hdg : degree M.terms M.d) (hc : check M m = true) (hm : ∀ t : Fin 7, m t ≤ 128)
    {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 7 ≤ q ∧ q ∣ Nat.gcd (n.choose 7) (n.choose j))
    (hF : 0 < aux M j (n-j)) (p t : ℕ) (hp : p.Prime) (hpi : 7 ≤ p)
    (ht : t < 7) (hd : top n 7 p ∣ n-t) :
    m t * depth n 7 p ≤ (aux M j (n-j)).factorization p + (7^128 : ℕ).factorization p := by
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
    (hc : check M m = true) (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 7 ≤ q ∧ q ∣ Nat.gcd (n.choose 7) (n.choose j))
    (hsep : j < n-j ∨ M.diag = 0) :
    ∃ F : ℕ, 0 < F ∧ F ≤ 2^B * n^D ∧
      ∀ p t : ℕ, p.Prime → 7 ≤ p → t < 7 → top n 7 p ∣ n-t →
        m t * depth n 7 p ≤ F.factorization p + (7^128 : ℕ).factorization p := by
  obtain ⟨ha,hb⟩ := size (by omega : n = j+(n-j)) hij (by omega) hsep hd hw hp
  rw [he] at hb
  exact ⟨_,ha,hb,prime_bound hd hc hm hij hj hbad ha⟩

end Erdos699.Seven.Jet.Skew
