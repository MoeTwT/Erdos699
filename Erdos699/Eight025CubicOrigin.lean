module

public import Erdos699.EightConicCount

/-!
# The first two rows force roots at bounded coefficients

The peak at offset one has exponent at most 876999 in millionths
after rounding down. Removing it leaves a large divisor distributed
between j and j-1.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Cubic025
open Finset Slots Nine ShortSpan ShortSpan.Three CyclicEight Residual

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 1600000

private theorem cap_one {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    ∃ p : ℕ, p.Prime ∧ slot n p = 1 ∧ low 9 1000000 n p ≤ 876999 ∧
      ∀ q ∈ indices 8, q ≠ p → slot n q ≠ 1 := by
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
  · have h := (PeakBoundary.range2015 hin hn hy h87 h118).2.1.2.2.1
    refine ⟨5,by decide,congrArg Quad.c hw,h.trans (by decide),?_⟩
    intro q hq hne
    rcases four_cases hq with rfl|rfl|rfl|rfl
    · exact ne_of_eq_of_ne (congrArg Quad.a hw) (by decide)
    · exact ne_of_eq_of_ne (congrArg Quad.b hw) (by decide)
    · exact (hne rfl).elim
    · exact ne_of_eq_of_ne (congrArg Quad.d hw) (by decide)
  · have h := (PeakBoundary.range5102 hin hn hy h87 h118).2.1.2.1
    refine ⟨3,by decide,congrArg Quad.b hw,h.trans (by decide),?_⟩
    intro q hq hne
    rcases four_cases hq with rfl|rfl|rfl|rfl
    · exact ne_of_eq_of_ne (congrArg Quad.a hw) (by decide)
    · exact (hne rfl).elim
    · exact ne_of_eq_of_ne (congrArg Quad.c hw) (by decide)
    · exact ne_of_eq_of_ne (congrArg Quad.d hw) (by decide)
  · have h := (PeakBoundary.range1025 hin hn hy h87 h118).2.1.1
    refine ⟨2,by decide,congrArg Quad.a hw,h.trans (by decide),?_⟩
    intro q hq hne
    rcases four_cases hq with rfl|rfl|rfl|rfl
    · exact (hne rfl).elim
    · exact ne_of_eq_of_ne (congrArg Quad.b hw) (by decide)
    · exact ne_of_eq_of_ne (congrArg Quad.c hw) (by decide)
    · exact ne_of_eq_of_ne (congrArg Quad.d hw) (by decide)

private theorem reduce {n B x : ℕ} (hd : n ∣ B*x) : n ∣ B*Nat.gcd n x := by
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (dvd_mul_left _ _) hd

private theorem power_cut {a n P : ℕ} (ha : 1 < a) (hc : 840 ≤ a^10)
    (hn : a^100000000 ≤ n) (hp : P^1000000 ≤ n^877000)
    (h : n ≤ 840*P*a^64*a^64) : False := by
  have h0 := ha.trans_le ((Nat.le_self_pow (by decide : 100000000 ≠ 0) a).trans hn)
  have hle : n ≤ a^138 * P := by
    have he : a^138 * P = a^10 * P * a^64 * a^64 := by
      rw [show 138 = 10+64+64 by decide, pow_add, pow_add]
      ring
    rw [he]
    exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)))
  have hb : (a^138)^1000000 ≤ n^2 := by
    rw [← pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left hn 2)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hu := Nat.pow_le_pow_left hle 1000000
  rw [mul_pow] at hu
  have he := hu.trans (Nat.mul_le_mul hb hp)
  rw [← pow_add] at he
  exact (Nat.pow_lt_pow_right h0 (by decide : 2+877000 < 1000000)).not_ge he

private theorem power_zero {a n g : ℕ} (ha : 1 < a) (hn : a^100000000 ≤ n)
    (hu : n^166099 ≤ g^1000000) : a^64 < g := by
  by_contra! hs
  have h := (Nat.le_self_pow (by decide : 166099 ≠ 0) n).trans
    (hu.trans (Nat.pow_le_pow_left hs 1000000))
  rw [← pow_mul] at h
  exact (Nat.pow_lt_pow_right ha (by decide : 64*1000000 < 100000000)).not_ge (hn.trans h)

theorem gcd_zero {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) : 2^64 < Nat.gcd n j :=
  power_zero (by decide) (large hij hj hbad) (Conic025.gcd_power hij hj hbad hr)

theorem gcd_one {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    ∃ z : ℕ, z ≤ 1 ∧ 2^64 < Nat.gcd (n-1) (j-z) := by
  obtain ⟨p,hp,_,hl,hu⟩ := cap_one hij hj hbad hr
  let P := top n 9 p
  have hn : 1 < n := by omega
  have hP : 0 < P := pow_pos hp.pos _
  have hallow : Row.allowed (n-1) 8 (420*P) := by
    intro q k hq hqk hh
    by_cases hk : k = 0
    · simp [hk]
    have hm : q ∈ indices 8 := by
      have hq8 : q ≠ 8 := by rintro rfl; exact (by decide : ¬Nat.Prime 8) hq
      have hqle := Nat.le_self_pow hk q
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),hq⟩
    have e (i : ℕ) (hi : 1 < i) : k ≤ depth n i q :=
      ((hq.pow_dvd_iff_le_factorization (by omega : n-1 ≠ 0)).mp hqk).trans
        (le_sup (f:=fun a => (n-a).factorization q) (mem_range.mpr hi))
    by_cases hqp : q = p
    · subst q
      exact dvd_mul_of_dvd_right (pow_dvd_pow p (e 9 (by decide))) _
    have ht := slot_lt n q
    have hnz := hu q hm hqp
    have he := (pow_dvd_pow q (e 8 (by decide))).trans (slot_dvd n q)
    have hsmall : q^k < 8 := by
      by_contra! h8
      have h1 : n % q^k = 1 :=
        Eq.trans ((Nat.modEq_iff_dvd' (by omega : 1 ≤ n)).mpr hqk).symm
          (Nat.mod_eq_of_lt (by omega))
      have h2 : n % q^k = slot n q :=
        Eq.trans ((Nat.modEq_iff_dvd' (by omega : slot n q ≤ n)).mpr he).symm
          (Nat.mod_eq_of_lt (by omega))
      exact hnz (h2.symm.trans h1)
    have hdiv : ∀ v : Fin 8, 0 < v.val → v.val ∣ 420 := by decide +kernel
    exact dvd_mul_of_dvd_left (hdiv ⟨q^k,hsmall⟩ (pow_pos hq.pos _)) _
  have hs : n-1 ∣ 420*P*(j*(j-1)) := by
    simpa [Finset.prod_range_succ, Nat.dist_eq_max_sub_min] using
      Row.support (a:=0) (q:=1) (t:=1) hij hj hbad (by decide) hallow (by positivity)
  rw [← mul_assoc] at hs
  have hs' := reduce hs
  rw [Nat.mul_right_comm] at hs'
  have hd := reduce hs'
  have hd' := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hP)
    (Nat.gcd_pos_of_pos_left _ (by omega))) (Nat.gcd_pos_of_pos_left _ (by omega))) hd
  by_contra! hv
  have hz : Nat.gcd (n-1) j ≤ 2^64 := by simpa using hv 0 (by decide)
  have h1 := hv 1 le_rfl
  have he := hd'.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hz)
  refine power_cut (P:=P) (by decide : 1 < 2) (by decide) (large hij hj hbad) ?_ ?_
  · apply (Nat.le_pow_clog hn _).trans
    unfold low levelAt at hl
    exact Nat.pow_le_pow_right (by omega) (by unfold P; omega)
  · omega

end Erdos699.Peaks.Eight.Cubic025
