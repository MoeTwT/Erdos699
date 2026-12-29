module

public import Erdos699.EightConicRows
public import Erdos699.Eight025Ranges

/-!
# A large common divisor at the origin

Only the prime at offset zero can contribute more than its part of 420
to the small-prime factor of the row. The column must absorb all of the
remaining factor. This gives a lower bound for gcd(n,j) and forces any
sufficiently small integral polynomial vanishing at (n,j) to pass through
the origin.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Conic025
open Finset Slots Nine ShortSpan ShortSpan.Three CyclicEight Residual

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 1600000

private theorem cap {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    ∃ p : ℕ, p.Prime ∧ slot n p = 0 ∧ low 9 1000000 n p ≤ 833899 ∧
      ∀ q ∈ indices 8, q ≠ p → slot n q ≠ 0 := by
  have hw := slot_pack hij hj hbad
  have ht := slot_lt n
  have hd := slot_dvd n
  have hs : (Quad.pack (slot n)).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad hs (hd 2) (hd 3) (hd 5) (hd 7)
  have hn := high_height hij hj hbad (by
    rcases hr with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    exact Or.inr (Or.inr (Or.inl h)))
  have hy : (levels n).LE (levels n) := ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  have hv := vector_le n j (slot n)
  have h87 := (lower87 hij hj hbad ht hd hw (by
    rcases hr with r|r|r <;> rw [r] <;> decide +kernel)).trans (Quad.dot_mono _ hv)
  have h118 := (lower118 hij hj hbad ht hd hw (by
    rcases hr with r|r|r <;> rw [r] <;> decide +kernel)).trans (Quad.dot_mono _ hv)
  rcases hr with r|r|r <;> rw [r] at h87 h118 hw
  · have h := (PeakBoundary.range2015 hin hn hy h87 h118).2.1.2.1
    refine ⟨3,by decide,congrArg Quad.b hw,h.trans (by decide),?_⟩
    intro q hq hne
    rcases four_cases hq with rfl|rfl|rfl|rfl
    · exact ne_of_eq_of_ne (congrArg Quad.a hw) (by decide)
    · exact (hne rfl).elim
    · exact ne_of_eq_of_ne (congrArg Quad.c hw) (by decide)
    · exact ne_of_eq_of_ne (congrArg Quad.d hw) (by decide)
  · have h := (PeakBoundary.range5102 hin hn hy h87 h118).2.1.2.2.1
    refine ⟨5,by decide,congrArg Quad.c hw,h,?_⟩
    intro q hq hne
    rcases four_cases hq with rfl|rfl|rfl|rfl
    · exact ne_of_eq_of_ne (congrArg Quad.a hw) (by decide)
    · exact ne_of_eq_of_ne (congrArg Quad.b hw) (by decide)
    · exact (hne rfl).elim
    · exact ne_of_eq_of_ne (congrArg Quad.d hw) (by decide)
  · have h := (PeakBoundary.range1025 hin hn hy h87 h118).2.1.2.1
    refine ⟨3,by decide,congrArg Quad.b hw,h.trans (by decide),?_⟩
    intro q hq hne
    rcases four_cases hq with rfl|rfl|rfl|rfl
    · exact ne_of_eq_of_ne (congrArg Quad.a hw) (by decide)
    · exact (hne rfl).elim
    · exact ne_of_eq_of_ne (congrArg Quad.c hw) (by decide)
    · exact ne_of_eq_of_ne (congrArg Quad.d hw) (by decide)

private theorem promote {P n g : ℕ} (hn : 1 < n) (hl : 420^1000000 ≤ n)
    (hp : P^1000000 ≤ n^833900) (hd : n ≤ 420 * P * g) :
    n^166099 ≤ g^1000000 := by
  have h := Nat.pow_le_pow_left hd 1000000
  rw [mul_pow, mul_pow] at h
  have he := h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hl hp))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n * n^833900 by positivity)
  rw [← pow_succ', ← pow_add]
  rw [← pow_succ'] at he
  exact he

private theorem raise_bound {a c n : ℕ} (hn : a^100000000 ≤ n) (ha : 0 < a)
    (hc : c ≤ a^9) : c^1000000 ≤ n := by
  apply le_trans _ hn
  apply (Nat.pow_le_pow_left hc 1000000).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right ha (by decide)

private theorem lower_constant {a n g : ℕ} (hn : a^100000000 ≤ n) (ha : 1 < a)
    (hu : n^166099 ≤ g^1000000) : a^48 < g := by
  by_contra! hs
  have h := (Nat.le_self_pow (by decide : 166099 ≠ 0) n).trans
    (hu.trans (Nat.pow_le_pow_left hs 1000000))
  rw [← pow_mul] at h
  exact (Nat.pow_lt_pow_right ha (by decide : 48*1000000 < 100000000)).not_ge (hn.trans h)

theorem gcd_power {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    n^166099 ≤ (Nat.gcd n j)^1000000 := by
  obtain ⟨p,hp,_,hl,hu⟩ := cap hij hj hbad hr
  let P := top n 9 p
  have hn : 1 < n := by omega
  have hP : 0 < P := pow_pos hp.pos _
  have hallow : Row.allowed (n-0) 8 (420*P) := by
    intro q k hq hqk hh
    by_cases hk : k = 0
    · simp [hk]
    have hm : q ∈ indices 8 := by
      have hq8 : q ≠ 8 := by rintro rfl; exact (by decide : ¬Nat.Prime 8) hq
      have hqle := Nat.le_self_pow hk q
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),hq⟩
    have e (i : ℕ) (hi : 0 < i) : k ≤ depth n i q :=
      ((hq.pow_dvd_iff_le_factorization (by omega : n-0 ≠ 0)).mp hqk).trans
        (le_sup (f:=fun a => (n-a).factorization q) (mem_range.mpr hi))
    by_cases hqp : q = p
    · subst q
      exact dvd_mul_of_dvd_right (pow_dvd_pow p (e 9 (by decide))) _
    have ht := slot_lt n q
    have hnz := hu q hm hqp
    have he := (pow_dvd_pow q (e 8 (by decide))).trans (slot_dvd n q)
    rw [Nat.sub_zero] at hqk
    have hh' : q^k ∣ slot n q := by
      simpa only [Nat.sub_sub_self (by omega : slot n q ≤ n)] using Nat.dvd_sub hqk he
    have hsmall := Nat.le_of_dvd (by omega : 0 < slot n q) hh'
    have hdiv : ∀ v : Fin 8, 0 < v.val → v.val ∣ 420 := by decide +kernel
    exact dvd_mul_of_dvd_left (hdiv ⟨q^k,by omega⟩ (pow_pos hq.pos _)) _
  have hs : n ∣ 420*P*j := by
    simpa [Nat.dist_eq_max_sub_min] using
      Row.support (a:=0) (q:=1) (t:=0) hij hj hbad (by decide) hallow (by positivity)
  have hd : n ∣ 420*P*Nat.gcd n j := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left _ _) hs
  apply promote hn _ _ (Nat.le_of_dvd (Nat.mul_pos (by positivity)
    (Nat.gcd_pos_of_pos_left j (by omega))) hd)
  · exact raise_bound (large hij hj hbad) (by decide) (by decide)
  · apply (Nat.le_pow_clog hn _).trans
    unfold low levelAt at hl
    exact Nat.pow_le_pow_right (by omega) (by unfold P; omega)

theorem gcd_large {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) : 2^48 < Nat.gcd n j := by
  exact lower_constant (large hij hj hbad) (by decide) (gcd_power hij hj hbad hr)

end Erdos699.Peaks.Eight.Conic025
