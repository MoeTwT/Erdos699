module

public import Erdos699.SevenJetPack
import all Erdos699.SevenJetPack
import all Erdos699.SevenTaylor
import all Erdos699.SevenJetModel
import all Erdos699.SevenRamp

/-!
# Interpolation with signed coefficients

Two nonnegative tables encode the positive and negative parts of a
polynomial. Equality of their packed residues checks the required
Taylor coefficients. Nonvanishing is a separate hypothesis, so one
can choose between two polynomials with the same multiplicities.
-/

@[expose] public section
namespace Erdos699.Seven.Jet.Signed
open Peaks Peaks.Slots Finset Pack

def valid (L R : List Term) (s t r : ℕ) : Bool :=
  (List.range r).all fun i => (List.range (r-i)).all fun j =>
    decide (jet L ((s:ℤ)-8) ((t:ℤ)-8) i j = jet R ((s:ℤ)-8) ((t:ℤ)-8) i j)

private theorem recover {L R : List Term} {a b : ℤ} {D r : ℕ} {B : ℤ}
    (hd : degree L D) (hdR : degree R D) (hb : B ≠ 0)
    (hw : (weight L + weight R) * 9^D < B.natAbs)
    (ha : a.natAbs ≤ 8) (hc : b.natAbs ≤ 8)
    (hp : B^(r*r) ∣ evaluate L (B^r+a) (B^(r+1)+b) -
      evaluate R (B^r+a) (B^(r+1)+b)) (i j : ℕ) (hi : i+j < r) :
    jet L a b i j = jet R a b i j := by
  have hd' : degree L (D+r) := fun w h => (hd w h).trans (Nat.le_add_right _ _)
  have hdR' : degree R (D+r) := fun w h => (hdR w h).trans (Nat.le_add_right _ _)
  let S := range (D+r+1) ×ˢ range (D+r+1)
  let f := fun z : ℕ × ℕ => jet L a b z.1 z.2 - jet R a b z.1 z.2
  have hs : B^(r*r) ∣ ∑ z ∈ S, f z * B^(slot r z) := by
    rw [expansion hd', expansion hdR', ← sum_sub_distrib] at hp
    simp only [← sum_sub_distrib, ← sub_mul] at hp
    unfold S
    rw [sum_product]
    have hid (u v : ℕ) : B^(r*(u+v)+v) = (B^r)^u * (B^(r+1))^v := by
      rw [←pow_mul, ←pow_mul, ←pow_add]
      congr 1
      ring
    simp only [f, slot, hid]
    exact hp
  have hsmall (z : ℕ × ℕ) : (f z).natAbs < B.natAbs := by
    unfold f
    rw [Nat.add_mul] at hw
    have hu := jet_le hd ha hc z.1 z.2
    have hv := jet_le hdR ha hc z.1 z.2
    omega
  apply sub_eq_zero.mp
  exact unpack hb hsmall hs (i,j)
    (mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),mem_range.mpr (by dsimp; omega)⟩)
    (small_slot.mpr hi)

theorem valid_of_packed {L R : List (List ℕ)} {D h r s t : ℕ}
    (hd : degree (terms L) D) (hdR : degree (terms R) D)
    (hb : (weight (terms L) + weight (terms R)) * 9^D < 2^h)
    (hst : s+t < 7) (hh : 3 ≤ h) (hp : packed L h r s t = packed R h r s t) :
    valid (terms L) (terms R) s (t+8-s) r = true := by
  simp only [valid, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro i hi j hj
  have hr : 0 < r := by omega
  have ha : 8 ≤ 2^(h*r) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (hh.trans (Nat.le_mul_of_pos_right _ hr))
  have hd' : 8 ≤ 2^(h*(r+1)) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (hh.trans (Nat.le_mul_of_pos_right _ (by omega)))
  have he := (packed_mod R h r s t).symm
  rw [← hp] at he
  have he' := Nat.modEq_iff_dvd.mp (he.trans (packed_mod L h r s t))
  rw [horner_eval, horner_eval, cast_eval (by omega) (by omega),
    cast_eval (by omega) (by omega)] at he'
  let B : ℤ := ↑((2:ℕ)^h)
  have hx : ((↑(2^(h*r)-(8-s)+8 : ℕ) : ℤ)-8) = B^r+((s:ℤ)-8) := by
    dsimp only [B]
    rw [← Nat.cast_pow, ← pow_mul]
    omega
  have hy : ((↑(2^(h*(r+1))+(t-s)-(s-t)+8 : ℕ) : ℤ)-8) =
      B^(r+1)+((↑(t+8-s) : ℤ)-8) := by
    dsimp only [B]
    rw [← Nat.cast_pow, ← pow_mul]
    omega
  have hm : (↑((2:ℕ)^(h*r*r)) : ℤ) = B^(r*r) := by
    dsimp only [B]
    rw [← Nat.cast_pow, ← pow_mul, Nat.mul_assoc]
  rw [hx,hy,hm] at he'
  apply recover hd hdR (by dsimp [B]; positivity) _ (by omega) (by omega) he' i j (by omega)
  simpa only [B, Int.natAbs_natCast] using hb


def value (L R : List Term) (x y : ℕ) : ℤ :=
  (eval L x y : ℤ) - eval R x y

theorem value_horner (L R : List (List ℕ)) (x y : ℕ) :
    value (terms L) (terms R) (x+8) (y+8) = (horner L x y : ℤ) - horner R x y := by
  rw [value, horner_eval, horner_eval]

private theorem divides {L R : List Term} {D x y s t q r : ℕ}
    (hd : degree L D) (hdR : degree R D)
    (hx : 8 ≤ x) (hy : 8 ≤ y) (hs : s ≡ x [MOD q]) (ht : t ≡ y [MOD q])
    (hv : valid L R s t r = true) : q^r ∣ (value L R x y).natAbs := by
  have hxq := Nat.modEq_iff_dvd.mp hs
  have hyq := Nat.modEq_iff_dvd.mp ht
  simp only [valid,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hv
  rw [← Int.natCast_dvd, value, Nat.cast_pow, cast_eval hx hy, cast_eval hx hy,
    show (x:ℤ)-8 = (x-s : ℤ)+(s-8) by ring,
    show (y:ℤ)-8 = (y-t : ℤ)+(t-8) by ring, expansion hd, expansion hdR,
    ← sum_sub_distrib]
  apply dvd_sum
  intro i _
  rw [← sum_sub_distrib]
  apply dvd_sum
  intro j _
  rw [← sub_mul]
  by_cases h : i+j < r
  · rw [hv i (by omega) j (by omega),sub_self,zero_mul]
    exact dvd_zero _
  apply dvd_mul_of_dvd_right
  apply (pow_dvd_pow (q:ℤ) (by omega : r ≤ i+j)).trans
  rw [pow_add]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd hxq _) (pow_dvd_pow_of_dvd hyq _)

def check (M : Model) (R : List Term) (m : ℕ → ℕ) : Bool :=
  (List.range 7).all fun s => (List.range (7-s)).all fun t =>
    valid M.terms R s (t+8-s) (m (s+t) - M.fixed s t)

private noncomputable def aux (M : Model) (R : List Term) (x y : ℕ) :=
  M.side x * M.side y * (y-x)^M.diag * Model.conic x y ^ M.tilt *
    (value M.terms R x (y+8-x)).natAbs

private theorem size {M : Model} {R : List Term} {B x y n : ℕ}
    (he : n = x+y) (hx : 7 < x) (hy : x ≤ y)
    (hsep : x < y ∨ M.diag = 0) (hd : degree M.terms M.d) (hdR : degree R M.d)
    (hw : weight M.terms + weight R ≤ 2^B) (hp : value M.terms R x (y+8-x) ≠ 0) :
    0 < aux M R x y ∧ aux M R x y ≤ 2^B*n^M.total := by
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
  have hb : (value M.terms R x (y+8-x)).natAbs ≤ 2^B*n^M.d :=
by
      have ha := upper hd (by omega : x ≤ n) (by omega : y+8-x ≤ n) (by omega)
      have hc' := upper hdR (by omega : x ≤ n) (by omega : y+8-x ≤ n) (by omega)
      have hw' := Nat.mul_le_mul_right (n^M.d) hw
      rw [Nat.add_mul] at hw'
      unfold value
      omega
  refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (M.side_pos hx)
    (M.side_pos hxy)) hdiag) (pow_pos hc _))
    (by omega), ?_⟩
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (M.side_le (show x ≤ n by omega)) (M.side_le (show y ≤ n by omega)))
    (Nat.pow_le_pow_left (show y-x ≤ n by omega) M.diag))
    (Nat.pow_le_pow_left hu M.tilt)) hb).trans_eq ?_
  unfold Model.total
  rw [pow_add, pow_add, pow_add, pow_mul n _ 2, pow_mul n 2 M.tilt,
    pow_two (n^(∑ a ∈ range 7, M.axis a))]
  exact (show ∀ a b c d e : ℕ, a*a*b*c*(d*e) = d*(a*a*b*c*e) by intros; ring) _ _ _ _ _

private theorem labels {M : Model} {R : List Term} {m : ℕ → ℕ} {x y s t q : ℕ}
    (hd : degree M.terms M.d) (hdR : degree R M.d) (hv : check M R m = true)
    (hx : 7 < x) (hy : x ≤ y) (hst : s+t < 7)
    (hs : s ≡ x [MOD q]) (ht : t ≡ y [MOD q]) : q^m (s+t) ∣ aux M R x y := by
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
  have hp := divides hd hdR hx (by omega : 8 ≤ y+8-x) hs ht' (hv s (by omega) t (by omega))
  apply (pow_dvd_pow q (by omega :
    m (s+t) ≤ M.fixed s t + (m (s+t) - M.fixed s t))).trans
  rw [pow_add]
  apply mul_dvd_mul _ hp
  unfold Model.fixed
  rw [pow_add,pow_add,pow_add]
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (M.side_dvd (by omega) hs)
    (M.side_dvd (by omega) ht)) hl) hc

private theorem prime_bound_wide {M : Model} {R : List Term} {b : ℕ} {m : ℕ → ℕ}
    (hdg : degree M.terms M.d) (hdR : degree R M.d) (hc : check M R m = true) (hm : ∀ t : Fin 7, m t ≤ b)
    {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 7 ≤ q ∧ q ∣ Nat.gcd (n.choose 7) (n.choose j))
    (hF : 0 < aux M R j (n-j)) (p t : ℕ) (hp : p.Prime) (hpi : 7 ≤ p)
    (ht : t < 7) (hd : top n 7 p ∣ n-t) :
    m t * depth n 7 p ≤ (aux M R j (n-j)).factorization p + (7^b : ℕ).factorization p := by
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
  exact labels hdg hdR hc hij (by omega) (hs'.trans_lt ht) (Nat.mod_mod _ _) (Nat.mod_mod _ _)

/-- The weighted numerator assembled from the explicit certificate. -/
theorem witness {M : Model} {R : List Term} {b : ℕ} {m : ℕ → ℕ} {D B n j : ℕ}
    (he : M.total = D) (hd : degree M.terms M.d) (hdR : degree R M.d) (hw : weight M.terms + weight R ≤ 2^B)
    (hp : value M.terms R j (n-j+8-j) ≠ 0) (hm : ∀ t : Fin 7, m t ≤ b)
    (hc : check M R m = true) (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 7 ≤ q ∧ q ∣ Nat.gcd (n.choose 7) (n.choose j))
    (hsep : j < n-j ∨ M.diag = 0) :
    ∃ F : ℕ, 0 < F ∧ F ≤ 2^B * n^D ∧
      ∀ p t : ℕ, p.Prime → 7 ≤ p → t < 7 → top n 7 p ∣ n-t →
        m t * depth n 7 p ≤ F.factorization p + (7^b : ℕ).factorization p := by
  obtain ⟨ha,hb⟩ := size (by omega : n = j+(n-j)) hij (by omega) hsep hd hdR hw hp
  rw [he] at hb
  exact ⟨_,ha,hb,prime_bound_wide hd hdR hc hm hij hj hbad ha⟩

end Erdos699.Seven.Jet.Signed
