module

public import Erdos699.EightAdaptiveInterp
public import Erdos699.EightAdaptiveHeight
public import Erdos699.EightAdaptiveBudget
public import Erdos699.EightSix2061Overlap
public import Erdos699.EightMixedCount

/-!
# An absolute gap for the entire order 2061

Transfer interpolation conditions before constructing the polynomials.
The constant Taylor coefficients have the required prime powers even
when the two rows lie on opposite sides of the former partition.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Adaptive
open Slots Nine Abs Polynomial

set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

private def factor (n m : ℕ) (K : ℕ → ℕ) (p : ℕ) :=
  p ^ min (depth n 9 p * K p) (depth m 9 p)

private theorem factor_dvd {n m r p s t i : ℕ} {K : ℕ → ℕ} {A B D : ℤ[X]}
    (hs : s ≤ n) (ht : t ≤ m) (hn : top n 9 p ∣ n-s) (hm : top m 9 p ∣ m-t)
    (hz : ∀ j < K p + (r/510+2), jet (form A B D t) s j = 0) (hi : i < (r/510+3)) :
    factor n m K p ∣ (jet (form A B D m) n i).natAbs := by
  let q := factor n m K p
  have hd : q ∣ (n-s)^(K p + (r/510+2) - i) := by
    have hd' : q ∣ (top n 9 p)^(K p) := by
      rw [top, ← pow_mul]
      exact pow_dvd_pow p (min_le_left _ _)
    exact hd'.trans ((pow_dvd_pow_of_dvd hn _).trans (pow_dvd_pow _ (by omega)))
  have he : q ∣ m-t := (pow_dvd_pow p (min_le_right _ _)).trans hm
  have hd' : (q:ℤ) ∣ jet (form A B D t) n i := by
    refine dvd_trans ?_ (jet_shift_dvd hs hz)
    exact_mod_cast hd
  have he' : (q:ℤ) ∣ (m:ℤ) - t := by
    rw [← Nat.cast_sub ht]
    exact_mod_cast he
  change (q:ℤ).natAbs ∣ _
  apply Int.natAbs_dvd_natAbs.mpr
  rw [show jet (form A B D m) n i = jet (form A B D t) n i +
      ((m:ℤ)-t) * (jet B n i + ((m:ℤ)+t)*jet D n i) by rw [jet_form, jet_form]; ring]
  exact dvd_add hd' (dvd_mul_of_dvd_left he' _)


private theorem factor_lower {n m h p : ℕ} (K : ℕ → ℕ) (hn : 0 < n) (hp : 0 < p)
    (hlm : n^h ≤ m) :
    n^min (K p * low 9 1000000 n p) (h * low 9 1000000 m p) ≤
      (factor n m K p)^1000000 := by
  unfold factor
  rcases le_total (depth n 9 p * K p) (depth m 9 p) with w | w
  · rw [min_eq_left w, pow_mul p, ← pow_mul (p ^ depth n 9 p),
      Nat.mul_comm (K p) 1000000, pow_mul (p ^ depth n 9 p)]
    refine (Nat.pow_le_pow_right hn (min_le_left _ _)).trans ?_
    rw [Nat.mul_comm (K p), pow_mul]
    exact Nat.pow_le_pow_left (low_pow _ _ _ hp) _
  · rw [min_eq_right w]
    refine (Nat.pow_le_pow_right hn (min_le_right _ _)).trans ?_
    rw [pow_mul n]
    exact (Nat.pow_le_pow_left hlm _).trans (low_pow _ _ _ hp)

private theorem product_dvd {n m Z : ℕ} {K : ℕ → ℕ} (hd : ∀ p ∈ indices 8, factor n m K p ∣ Z) :
    factor n m K 2 * factor n m K 3 * factor n m K 5 * factor n m K 7 ∣ Z := by
  have hc {p q : ℕ} (h : Nat.Coprime p q) :
      Nat.Coprime (factor n m K p) (factor n m K q) := h.pow _ _
  have h23 := (hc (by decide : Nat.Coprime 2 3)).mul_dvd_of_dvd_of_dvd
    (hd 2 (by decide)) (hd 3 (by decide))
  have h57 := (hc (by decide : Nat.Coprime 5 7)).mul_dvd_of_dvd_of_dvd
    (hd 5 (by decide)) (hd 7 (by decide))
  rw [Nat.mul_assoc _ (factor n m K 5)]
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ h23 h57
  rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  exact ⟨⟨hc (by decide), hc (by decide)⟩, ⟨hc (by decide), hc (by decide)⟩⟩

private theorem force_zero {n m r i : ℕ} {K : ℕ → ℕ} {A B D : ℤ[X]} (hn : 0 < n) (hlm : n^(r-(r/510+3)) ≤ m)
    (hl : let L := low 9 1000000 n; let M := low 9 1000000 m; let h := r-(r/510+3)
          2380000*h ≤ min (K 2*L 2) (h*M 2) + min (K 3*L 3) (h*M 3) +
            min (K 5*L 5) (h*M 5) + min (K 7*L 7) (h*M 7))
    (hv : ∀ p ∈ indices 8, ∃ s t : ℕ, s ≤ n ∧ t ≤ m ∧ top n 9 p ∣ n-s ∧ top m 9 p ∣ m-t ∧
      ∀ j < K p + (r/510+2), jet (form A B D t) s j = 0)
    (hi : i < (r/510+3)) (hu : (jet (form A B D m) n i).natAbs^1000000 < n^(2380000*(r-(r/510+3)))) :
    jet (form A B D m) n i = 0 := by
  by_contra hne
  have hd (p : ℕ) (hp : p ∈ indices 8) : factor n m K p ∣ (jet (form A B D m) n i).natAbs := by
    obtain ⟨s,t,hs,ht,h1,h2,hz⟩ := hv p hp
    exact factor_dvd hs ht h1 h2 hz hi
  have hprod := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (product_dvd hd)
  have fh (p : ℕ) (hp : 0 < p) := factor_lower K hn hp hlm
  have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (fh 2 (by decide)) (fh 3 (by decide))) (fh 5 (by decide))) (fh 7 (by decide))
  rw [← pow_add, ← pow_add, ← pow_add, ← mul_pow, ← mul_pow, ← mul_pow] at hh
  exact hu.not_ge ((Nat.pow_le_pow_right hn hl).trans
    (hh.trans (Nat.pow_le_pow_left hprod _)))

theorem gap2061 {n m j k r : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hrn : residues n 3 = ⟨2,0,6,1⟩) (hrm : residues m 3 = ⟨2,0,6,1⟩)
    (hr : 119 ≤ r) (hlm : n^(r-(3+min 1 (r/510))) ≤ m) (hum : m < n^(r-(2+min 1 (r/510)))) : False := by
  have hx := Residual.ranges_of_order hij hj hbad (Or.inl hrn)
  have hy := Residual.ranges_of_order hik hk hbad' (Or.inl hrm)
  have ho := Six2061.overlap hij hj hbad hrn hik hk hbad' hrm
  obtain ⟨K,hK,hl⟩ := budgetFive hx hy ho (h:=r-(r/510+3))
  have hp : ∀ a, primeFor a ∈ indices 8 := by decide +kernel
  let s := fun a => n % (primeFor a)^3
  let t := fun a => m % (primeFor a)^3
  have hs (a : Fin 4) : s a < 8 := (abs_position hij hj hbad (hp a)).1
  have ht (a : Fin 4) : t a < 8 := (abs_position hik hk hbad' (hp a)).1
  obtain ⟨A,B,D,hA,hB,hD,ha,hb,hd,hne,hz⟩ :=
    interpolate hr (fun p => K p + (r/510+2)) (by omega) s t hs ht
  have hn1 : 1 < n := by omega
  have hn := large hij hj hbad
  apply impossible hr hn hlm hA hB hD ha hb hd hne
  apply jet_dvd
  intro i hi
  have hlower : n^(r-(r/510+3)) ≤ m :=
    (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hn1) (by omega : r-(r/510+3) ≤ r-(3+min 1 (r/510)))).trans hlm
  refine force_zero (r:=r) (K:=K) (Nat.zero_lt_of_lt hn1) hlower hl ?_ hi
    (Adaptive.height_five hn hn1 hr hum hA hB hD ha hb hd i)
  intro p hp'
  obtain ⟨a,ha'⟩ : ∃ a : Fin 4, primeFor a = p := by
    rcases four_cases hp' with rfl|rfl|rfl|rfl <;> decide +kernel
  refine ⟨n % p^3, m % p^3, Nat.mod_le _ _, Nat.mod_le _ _,
    (abs_position hij hj hbad hp').2, (abs_position hik hk hbad' hp').2, ?_⟩
  simpa only [s,t,ha'] using hz a

private theorem chain_large {s : Finset ℕ} {P Q k : ℕ} (hq : 0 < Q) (hspan : 116*Q^k ≤ P^k)
    (hs : k < s.card) (hp : ∀ n ∈ s, 1 < n)
    (hg : ∀ n ∈ s, ∀ m ∈ s, n < m → n^P ≤ m^Q) :
    ∃ n ∈ s, ∃ m ∈ s, n^116 ≤ m := by
  let f := s.orderEmbOfFin rfl
  let z : Fin s.card := ⟨0,by omega⟩
  have hf (i : Fin s.card) : f i ∈ s := s.orderEmbOfFin_mem rfl i
  have h (i : ℕ) (hi : i < s.card) : (f z)^(P^i) ≤ (f ⟨i,hi⟩)^(Q^i) := by
    induction i with
    | zero => simp [z]
    | succ i ih =>
      have hlt : f ⟨i,by omega⟩ < f ⟨i+1,hi⟩ := f.strictMono (by exact Nat.lt_succ_self i)
      have ht := hg _ (hf _) _ (hf _) hlt
      rw [pow_succ P i, pow_mul, pow_succ Q i, Nat.mul_comm (Q^i), pow_mul]
      refine (Nat.pow_le_pow_left (ih (by omega)) P).trans ?_
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      exact Nat.pow_le_pow_left ht _
  refine ⟨f z,hf _,f ⟨k,hs⟩,hf _,?_⟩
  apply (Nat.pow_le_pow_iff_left (pow_ne_zero k hq.ne')).mp
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (hp _ (hf z))) hspan).trans (h k hs)

theorem count2061_five {s : Finset ℕ} (hr : ∀ n ∈ s, residues n 3 = ⟨2,0,6,1⟩)
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ 5 := by
  have hg (n : ℕ) (hn : n ∈ s) (m : ℕ) (hm : m ∈ s) (hlt : n < m) : n^259 ≤ m^100 := by
    obtain ⟨j,hij,hj,h₁⟩ := hbad n hn
    obtain ⟨k,hik,hk,h₂⟩ := hbad m hm
    exact (Residual.same_gap hij hj h₁ hik hk h₂ hlt (Or.inl (hr n hn))
      ((hr n hn).trans (hr m hm).symm)).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have hp (n : ℕ) (hn : n ∈ s) : 1 < n := by
    obtain ⟨j,hij,hj,_⟩ := hbad n hn
    omega
  by_contra! hs
  obtain ⟨n,hn,m,hm,h⟩ := chain_large (by decide : 0 < 100)
    (by decide : 116*100^5 ≤ 259^5) hs hp hg
  obtain ⟨j,hij,hj,h₁⟩ := hbad n hn
  obtain ⟨j',hij',hj',h₂⟩ := hbad m hm
  have hb := hp n hn
  have hl := Nat.le_log_of_pow_le hb h
  let r := Nat.log n m + 3 + min 1 (Nat.log n m / 506)
  refine gap2061 (r:=r) hij hj h₁ hij' hj' h₂ (hr n hn) (hr m hm)
    (by unfold r; omega) ?_ ?_
  · rw [show r-(3+min 1 (r/510)) = Nat.log n m by unfold r; omega]
    exact Nat.pow_log_le_self _ (Nat.ne_of_gt (Nat.zero_lt_of_lt (hp _ hm)))
  · rw [show r-(2+min 1 (r/510)) = Nat.log n m + 1 by unfold r; omega]
    exact Nat.lt_pow_succ_log_self hb m

theorem count2061 {s : Finset ℕ} (hr : ∀ n ∈ s, residues n 3 = ⟨2,0,6,1⟩)
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ 6 :=
  (count2061_five hr hbad).trans (by decide)

end Erdos699.Peaks.Eight.Adaptive
