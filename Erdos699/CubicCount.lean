module

public import Erdos699.CubicOdd

/-!
# Counting cubic rows with an integer cubic equation

The fifth-root exponent and the idea of separating fractions at fixed 2-adic
valuation come from Foundation-0, studies/erdos-open-progress/erdos_699/
approximation/counting.md (commit c39907d7ce752152622434be0f06df784a316293).
Instead of factoring M into groups of primes, we use just one positive
integer F. With L = 8F and Z = 3j(n−j)/(n−1), the identity
Z²(Z−3) = L u⁴ M² shows b = L u² M / Z is an integer. It gives
b³ + 3Lb = L²u²M. Compare b/u at a fixed H = 2^h and fixed F.
-/

@[expose] public section
namespace Erdos699I3
open Finset

/-- Count rows once even if several larger indices give a failure. -/
def CubicBad (n : ℕ) : Prop :=
  ∃ j : ℕ, 3 < j ∧ j ≤ n / 2 ∧
    ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)

namespace Counting

private def Eqn (H L u b : ℕ) : Prop :=
  L * u ^ 2 ≤ 2 * b ∧
  2 * b ^ 3 + 6 * L * b + 2 * L ^ 2 * u ^ 2 = H * L ^ 2 * u ^ 3

private theorem encode {H u M P L : ℕ} (hm : 2 * M + 2 = H * u)
    (hz : P + 3 ≤ 2 * M) (he : (P + 3) ^ 2 * P = L * u ^ 4 * M ^ 2) :
    ∃ b, Eqn H L u b := by
  have hd : P + 3 ∣ L * u ^ 2 * M := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    refine ⟨P * L, ?_⟩
    rw [← mul_assoc, he]
    ring
  obtain ⟨b, hb⟩ := hd
  have hM : 0 < M := by omega
  have hb2 : b ^ 2 = L * P := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < P + 3) 2)
    calc
      _ = ((P + 3) * b) ^ 2 := by rw [mul_pow]
      _ = (L * u ^ 4 * M ^ 2) * L := by rw [← hb]; ring
      _ = _ := by rw [← he]; ring
  refine ⟨b, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hM
    rw [hb]
    linarith only [Nat.mul_le_mul_right b hz]
  · calc
      _ = 2 * b * (b ^ 2 + 3 * L) + 2 * L ^ 2 * u ^ 2 := by ring
      _ = 2 * L * ((P + 3) * b) + 2 * L ^ 2 * u ^ 2 := by rw [hb2]; ring
      _ = (2 * M + 2) * L ^ 2 * u ^ 2 := by rw [← hb]; ring
      _ = _ := by rw [hm]; ring

private theorem profile {H u : ℕ} (ho : Odd u) (hbad : CubicBad (H * u)) :
    ∃ F : ℕ, 0 < F ∧ 2 * F * u ^ 3 < H ∧ ∃ b, Eqn H (8 * F) u b := by
  obtain ⟨j, hj, hjn, h⟩ := hbad
  have hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd ((H * u).choose 3) ((H * u).choose j) → p = 2 := by
    intro p hp hd
    have := hp.two_le
    by_contra hne
    exact h ⟨p, hp, by omega, hd⟩
  obtain ⟨M, P, F, hm, -, hz, hf, he⟩ :=
    i3_cubic_quotient hj (by omega) hg (Nat.dvd_mul_left u H) ho
  refine ⟨F, hf, ?_, encode hm hz he⟩
  have ht : F * u ^ 4 < M := by
    apply Nat.lt_of_mul_lt_mul_right (a := 8 * M ^ 2)
    calc
      _ = (P + 3) ^ 2 * P := by rw [he]; ring
      _ < (2 * M) ^ 2 * (2 * M) :=
        Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left hz 2) (by omega) (pow_pos (by omega) 2)
      _ = _ := by ring
  apply Nat.lt_of_mul_lt_mul_right (a := u)
  rw [mul_assoc (2 * F), ← pow_succ, show 3 + 1 = 4 from rfl, mul_assoc 2 F]
  omega

/-- For a fixed F two distinct odd parts must grow at least quadratically. -/
private theorem jump {H L u v b c : ℕ} (hl : 0 < L) (hu : 0 < u) (huv : u < v)
    (h : Eqn H L u b) (h' : Eqn H L v c) : u ^ 2 < 4 * v := by
  obtain ⟨hb, he⟩ := h
  obtain ⟨-, he'⟩ := h'
  have hv : 0 < v := by omega
  have hb0 : 0 < b := by have : 0 < L * u ^ 2 := by positivity
                         omega
  have hscale :
      2 * (b * v) ^ 3 + 6 * L * (b * v) * v ^ 2 + 2 * L ^ 2 * u ^ 2 * v ^ 2 * v =
      2 * (c * u) ^ 3 + 6 * L * (c * u) * u ^ 2 + 2 * L ^ 2 * u ^ 2 * v ^ 2 * u := by
    linear_combination he * v ^ 3 - he' * u ^ 3
  have hbc : b * v < c * u := by
    by_contra! hle
    have ha := Nat.pow_le_pow_left hle 3
    have hd := Nat.mul_le_mul (Nat.mul_le_mul_left (6 * L) hle) (Nat.pow_le_pow_left huv.le 2)
    have ht := Nat.mul_lt_mul_of_pos_left huv (by positivity : 0 < 2 * L ^ 2 * u ^ 2 * v ^ 2)
    omega
  have hcube := Nat.pow_le_pow_left (show b * v + 1 ≤ c * u from hbc) 3
  have hsmall : 3 * b ^ 2 < (3 * L * b + L ^ 2 * u ^ 2) * v := by
    apply Nat.lt_of_mul_lt_mul_right (a := v ^ 2)
    linarith only [hscale, hcube, Nat.zero_le (b * v),
      Nat.zero_le (6 * L * (c * u) * u ^ 2), Nat.zero_le (2 * L ^ 2 * u ^ 2 * v ^ 2 * u)]
  have ht : 3 * b < 5 * L * v := by
    apply Nat.lt_of_mul_lt_mul_right (a := b)
    linarith only [hsmall, Nat.mul_le_mul_right (L * v) hb]
  apply Nat.lt_of_mul_lt_mul_left (a := 3 * L)
  linarith only [ht, hb, Nat.zero_le (L * v)]

private theorem small_code {A H F u : ℕ} (_ha : 0 < A) (hh : H ≤ 8 * A ^ 4)
    (hu : 2 * A ≤ u) (hf : 2 * F * u ^ 3 < H) : F < A := by
  by_contra! h
  have hle := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) (Nat.pow_le_pow_left hu 3)
  linarith only [hf, hh, hle, Nat.zero_le (A ^ 4)]

private theorem isolated {A H F u v b c : ℕ} (ha : 0 < A) (hh : H ≤ 8 * A ^ 4)
    (hf : 0 < F) (hu : 2 * A ≤ u) (he : 2 * F * u ^ 3 < H)
    (he' : 2 * F * v ^ 3 < H) (hb : Eqn H (8 * F) u b)
    (hc : Eqn H (8 * F) v c) : ¬ u < v := by
  intro huv
  have hfa := small_code ha hh hu he
  have h2 : 2 ≤ A := by omega
  have hv : A ^ 2 < v := by
    have hJ := jump (by positivity) (by omega) huv hb hc
    linarith only [hJ, Nat.pow_le_pow_left hu 2]
  have hlt := Nat.pow_lt_pow_left hv (by decide : 3 ≠ 0)
  have h1 := Nat.mul_le_mul_right (v ^ 3) (Nat.mul_le_mul_left 2 hf)
  have h4 := Nat.mul_le_mul_right (A ^ 4) (Nat.pow_le_pow_left h2 2)
  linarith only [hlt, h1, h4, he', hh]

private def Val (h n : ℕ) : Prop := ∃ u : ℕ, Odd u ∧ n = 2 ^ h * u

private theorem fixed {a h : ℕ} (hh : h ≤ 4 * a + 3) (S : Finset ℕ)
    (hs : ∀ n ∈ S, CubicBad n ∧ Val h n) : S.card ≤ 2 * 2 ^ a := by
  classical
  let A := 2 ^ a
  let H := 2 ^ h
  have ha : 0 < A := by unfold A; positivity
  have hH : H ≤ 8 * A ^ 4 := by
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    rw [pow_add, mul_comm 4 a, pow_mul, mul_comm] at he
    exact he
  have hw : ∀ n : ↥S, ∃ u F b : ℕ, Odd u ∧ n.val = H * u ∧ 0 < F ∧
      2 * F * u ^ 3 < H ∧ Eqn H (8 * F) u b := by
    intro n
    obtain ⟨hbad, u, ho, hn⟩ := hs n.val n.property
    rw [hn] at hbad
    obtain ⟨F, hf, he, b, hb⟩ := profile ho hbad
    exact ⟨u, F, b, ho, hn, hf, he, hb⟩
  choose u F b hw' using hw
  let code (n : ↥S) := if u n < 2 * A then u n / 2 else A + F n
  have hcode (n : ↥S) : code n < 2 * A := by
    unfold code
    split
    · omega
    · have := small_code ha hH (by omega : 2 * A ≤ u n) (hw' n).2.2.2.1
      omega
  have hinj : Function.Injective code := by
    intro n m heq
    obtain ⟨hon, hn, hfn, hen, hbn⟩ := hw' n
    obtain ⟨hom, hm, hfm, hem, hbm⟩ := hw' m
    apply Subtype.ext
    rw [hn, hm]
    apply congrArg (H * ·)
    unfold code at heq
    split at heq <;> split at heq
    · have := Nat.odd_iff.mp hon
      have := Nat.odd_iff.mp hom
      omega
    · omega
    · omega
    · have he : F n = F m := by omega
      rw [← he] at hem hbm
      exact le_antisymm
        (le_of_not_gt (isolated ha hH hfn (by omega) hem hen hbm hbn))
        (le_of_not_gt (isolated ha hH hfn (by omega) hen hem hbn hbm))
  let f (n : ↥S) : Fin (2 * A) := ⟨code n, hcode n⟩
  have hf : Function.Injective f := fun _ _ he => hinj (congrArg Fin.val he)
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf

private def Low (k n : ℕ) : Prop := ∃ h < 4 * k, Val h n

private theorem low_count (k : ℕ) (S : Finset ℕ) (hs : ∀ n ∈ S, CubicBad n ∧ Low k n) :
    S.card + 8 ≤ 8 * 2 ^ k := by
  classical
  induction k generalizing S with
  | zero =>
    have he : S = ∅ := eq_empty_of_forall_notMem fun n hn => by
      obtain ⟨-, h, hh, -⟩ := hs n hn
      omega
    simp [he]
  | succ k ih =>
    let T := S.filter (Low k)
    let B := fun r : ℕ => S.filter (Val (4 * k + r))
    have ht := ih T fun n hn => ⟨(hs n (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩
    have hb : ((range 4).biUnion B).card ≤ 4 * (2 * 2 ^ k) := by
      simpa only [card_range] using card_biUnion_le_card_mul (range 4) B (2 * 2 ^ k) (by
        intro r hr
        have := mem_range.mp hr
        apply fixed (h := 4 * k + r) (by omega)
        intro n hn
        exact ⟨(hs n (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩)
    have hsub : S ⊆ T ∪ (range 4).biUnion B := by
      intro n hn
      obtain ⟨-, h, hh, hv⟩ := hs n hn
      by_cases hl : h < 4 * k
      · exact mem_union_left _ (mem_filter.mpr ⟨hn, h, hl, hv⟩)
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨h - 4 * k, mem_range.mpr (by omega), mem_filter.mpr ⟨hn, ?_⟩⟩
      rw [Nat.add_sub_of_le (by omega : 4 * k ≤ h)]
      exact hv
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [pow_succ]
    omega

/-- Through 2^(5k) there are at most 9·2^k − 8 possible cubic rows.
All dyadic valuations, including those ≥ 4k, are included. -/
theorem cubic_count (k : ℕ) (S : Finset ℕ)
    (hs : ∀ n ∈ S, n ≤ 2 ^ (5 * k) ∧ CubicBad n) :
    S.card + 8 ≤ 9 * 2 ^ k := by
  classical
  let T := S.filter (Low k)
  let U := (Icc 1 (2 ^ k)).image fun v => 2 ^ (4 * k) * v
  have ht := low_count k T fun n hn => ⟨(hs n (mem_filter.mp hn).1).2, (mem_filter.mp hn).2⟩
  have hu : U.card ≤ 2 ^ k := by
    refine card_image_le.trans ?_
    rw [Nat.card_Icc]
    omega
  have hsub : S ⊆ T ∪ U := by
    intro n hn
    obtain ⟨hl, j, hj, hjn, -⟩ := hs n hn
    obtain ⟨h, u, ho, he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
    rcases lt_or_ge h (4 * k) with hh | hh
    · exact mem_union_left _ (mem_filter.mpr ⟨hn, h, hh, u, ho, he⟩)
    have hd : 2 ^ (4 * k) ∣ n := he ▸ (Nat.pow_dvd_pow 2 hh).mul_right u
    obtain ⟨v, hv⟩ := hd
    apply mem_union_right
    apply mem_image.mpr
    refine ⟨v, mem_Icc.mpr ⟨?_, ?_⟩, hv.symm⟩
    · by_contra! h
      rw [show v = 0 by omega, mul_zero] at hv
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ (4 * k))
      rw [← hv, ← pow_add, show 4 * k + k = 5 * k by omega]
      exact hl
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

end Counting
end Erdos699I3
