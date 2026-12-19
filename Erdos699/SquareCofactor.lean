module

public import Erdos699.CubicValuation

/-!
# Common residues on divisors of the neighbors of a square root

For a bad cubic pair on a square row, let `H = X ± 1 = DQ`. If `Q` divides
either column `j` or `n-j`, then `X < 2^19 D^12`. In particular, the estimate
also applies to products of prime powers assigned the same residue.
-/

@[expose] public section
namespace Erdos699I3

private lemma sqDivTwo {V : ℤ} (hv : Odd V) : IsCoprime V 2 := by
  obtain ⟨u, hu⟩ := hv
  exact ⟨1, -u, by linear_combination hu⟩

private lemma sqDivNeighbors {V H : ℤ} (hv : Odd V)
    (hs : H = V + 2 ∨ H = V - 2) : IsCoprime V H := by
  obtain ⟨u, hu⟩ := hv
  rcases hs with h | h
  · exact ⟨u + 1, -u, by rw [h]; linear_combination hu⟩
  · exact ⟨1 - u, u, by rw [h]; linear_combination hu⟩

private lemma sqFirstQuotient {V H D Q k N e : ℤ}
    (he : e = 1 ∨ e = -1) (hs : H = V + 2 * e) (hh : H = D * Q)
    (hv : Odd V) (hn : N = H * V - 1)
    (hV : V ∣ Q * k * (Q * k - 1) * (Q * k + 1))
    (h3 : V ∣ 3 * (Q * k * (Q * k - 1)))
    (hN : N ∣ Q * k * (Q * k - 1) * (Q * k - 2)) :
    V ∣ 3 * k * (2 * k - e * D) ∧
    ∃ A d : ℤ, 4 * k * (D * V - k) * (2 * D * V - k) = N * A ∧
      A + D ^ 2 * k = d * V := by
  have hcp : IsCoprime V Q := by
    have hc := sqDivNeighbors hv (show H = V + 2 ∨ H = V - 2 by
      rcases he with h | h <;> rw [h] at hs <;> omega)
    obtain ⟨a, b, h⟩ := hc
    exact ⟨a, b * D, by rw [hh] at h; linear_combination h⟩
  have h0 : k ≡ D * V * (Q * k) [ZMOD N] :=
    Int.modEq_iff_dvd.mpr ⟨k, by rw [hn, hh]; ring⟩
  have hd : N ∣ k * (D * V - k) * (2 * D * V - k) := by
    apply Int.modEq_zero_iff_dvd.mp
    apply ((h0.mul ((Int.ModEq.refl (D * V)).sub h0)).mul
      ((Int.ModEq.refl (2 * D * V)).sub h0)).trans
    apply Int.modEq_zero_iff_dvd.mpr
    convert hN.mul_left ((D * V) ^ 3) using 1
    ring
  obtain ⟨b, hb⟩ := hd
  have ht : V ∣ k * (Q ^ 2 * k ^ 2 - 1) := by
    apply hcp.dvd_of_dvd_mul_left
    convert hV using 1
    ring
  have hu : V ∣ 3 * k * (Q * k - 1) := by
    apply hcp.dvd_of_dvd_mul_left
    convert h3 using 1
    ring
  obtain ⟨w, hw⟩ := ht
  obtain ⟨u, hu⟩ := hu
  have hq : D * Q = V + 2 * e := hh.symm.trans hs
  constructor
  · refine ⟨e * (D * u - 3 * k ^ 2), ?_⟩
    rcases he with rfl | rfl
    · linear_combination D * hu - 3 * k ^ 2 * hq
    · linear_combination -D * hu + 3 * k ^ 2 * hq
  · have hkv : V ∣ k * (4 * k ^ 2 - D ^ 2) := by
      refine ⟨D ^ 2 * w - k ^ 3 * (V + 4 * e), ?_⟩
      rcases he with rfl | rfl
      · linear_combination D ^ 2 * hw - k ^ 3 * (D * Q + V + 2) * hq
      · linear_combination D ^ 2 * hw - k ^ 3 * (D * Q + V - 2) * hq
    obtain ⟨t, ht⟩ := hkv
    refine ⟨4 * b, 4 * (H * b - 2 * D ^ 2 * k * V + 3 * D * k ^ 2) - t, ?_, ?_⟩
    · linear_combination 4 * hb
    · rw [hn] at hb
      linear_combination 4 * hb - ht

private lemma sqSecondQuotient {V H D k N e d A : ℤ}
    (he : e = 1 ∨ e = -1) (hs : H = V + 2 * e) (hv : Odd V) (hn : N = H * V - 1)
    (hz : V ∣ 3 * k * (2 * k - e * D))
    (ha : 4 * k * (D * V - k) * (2 * D * V - k) = N * A)
    (hd : A + D ^ 2 * k = d * V) :
    V ^ 2 ∣ 9 * A * ((3 * d - 2 * D ^ 3) * V - e * D ^ 3 - 2 * A) := by
  let z := 2 * k - e * D
  let B := D * V - k
  let W := 2 * D * V - k
  let L := (3 * d - 2 * D ^ 3) * V - e * D ^ 3 - 2 * A
  let P := z - 6 * D * V + 3 * e * D
  let R := 9 * D ^ 2 * V - 10 * e * D ^ 2
  let S := 9 * e * D ^ 3 - 2 * d * V - 4 * d * e
  have ht : 2 * L + z ^ 2 * P + z * V * R + V ^ 2 * S = 0 := by
    unfold L P R S z
    rw [hn, hs] at ha
    rcases he with he | he <;> rw [he] at ha ⊢
    · linear_combination 2 * ha + (2 * ((V + 2) * V - 1) - 4) * hd
    · linear_combination 2 * ha + (2 * ((V - 2) * V - 1) - 4) * hd
  have hB : V ∣ 3 * z * B := by
    convert dvd_sub (dvd_mul_right V (3 * z * D)) hz using 1
    unfold B z
    ring
  have hW : V ∣ 3 * z * W := by
    convert dvd_sub (dvd_mul_right V (6 * z * D)) hz using 1
    unfold W z
    ring
  have hprod : V ^ 2 ∣ 9 * B * W * (2 * L) := by
    have h1 : V ^ 2 ∣ 3 * z * B * (3 * z * W) := by
      rw [sq]
      exact mul_dvd_mul hB hW
    have h2 : V ^ 2 ∣ 3 * z * B * V := by
      rw [sq]
      exact mul_dvd_mul hB (dvd_refl V)
    convert dvd_neg.mpr (dvd_add (dvd_add (h1.mul_right P) (h2.mul_right (3 * W * R)))
      (dvd_mul_right (V ^ 2) (9 * B * W * S))) using 1
    linear_combination 9 * B * W * ht
  have hcp : IsCoprime V N := ⟨H, -1, by rw [hn]; ring⟩
  apply (hcp.pow_left : IsCoprime (V ^ 2) N).dvd_of_dvd_mul_left
  apply ((sqDivTwo hv).pow_left : IsCoprime (V ^ 2) 2).dvd_of_dvd_mul_left
  convert hprod.mul_left (4 * k) using 1
  change 2 * (N * (9 * A * L)) = 4 * k * (9 * B * W * (2 * L))
  unfold B W
  linear_combination -18 * L * ha

private lemma sqLinearRelation {V H D k N e d A T C : ℤ}
    (he : e = 1 ∨ e = -1) (hs : H = V + 2 * e) (hv : 0 < V) (hn : N = H * V - 1)
    (ha : 4 * k * (D * V - k) * (2 * D * V - k) = N * A)
    (hd : A + D ^ 2 * k = d * V)
    (hT : 9 * A * ((3 * d - 2 * D ^ 3) * V - e * D ^ 3 - 2 * A) = V ^ 2 * T)
    (hC : C = 3 * d ^ 2 - 6 * D ^ 3 * d + D ^ 6) :
    (2 * T - 9 * C) * A ≡ e * D ^ 3 * T [ZMOD V] := by
  have hP : 4 * (d * V - A) * (D ^ 3 * V - (d * V - A)) *
      (2 * D ^ 3 * V - (d * V - A)) - D ^ 6 * N * A = 0 := by
    rw [show d * V - A = D ^ 2 * k by omega]
    linear_combination D ^ 6 * ha
  rw [hn, hs] at hP
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-3 * T * d + 4 * T * D ^ 3 + 36 * d * (d - D ^ 3) * (d - 2 * D ^ 3), ?_⟩
  apply mul_left_cancel₀ (by positivity : V ^ 2 ≠ 0)
  rw [hC]
  rcases he with rfl | rfl
  · linear_combination -9 * hP + (2 * A - 3 * d * V + 4 * D ^ 3 * V - D ^ 3) * hT
  · linear_combination -9 * hP + (2 * A - 3 * d * V + 4 * D ^ 3 * V + D ^ 3) * hT

private lemma sqFinalDivisor {V D e d A T C L : ℤ}
    (he : e = 1 ∨ e = -1) (hD : IsCoprime V D) (ha : 0 < A)
    (hL : L = (3 * d - 2 * D ^ 3) * V - e * D ^ 3 - 2 * A)
    (hT : 9 * A * L = V ^ 2 * T)
    (hR : (2 * T - 9 * C) * A ≡ e * D ^ 3 * T [ZMOD V]) :
    (T = 0 ∧ V ∣ 9 * C) ∨ (T ≠ 0 ∧ V ∣ 9 * T * (4 * T - 9 * C)) := by
  have hL' : (2 * T - 9 * C) * L ≡ -(e * D ^ 3 * (4 * T - 9 * C)) [ZMOD V] := by
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hR
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-2 * q - (2 * T - 9 * C) * (3 * d - 2 * D ^ 3), ?_⟩
    rw [hL]
    linear_combination -2 * hq
  by_cases ht : T = 0
  · left
    refine ⟨ht, ?_⟩
    have hL0 : L = 0 := by
      rw [ht, mul_zero] at hT
      exact (mul_eq_zero.mp hT).resolve_left (by positivity)
    rw [hL0, mul_zero, ht] at hL'
    have h := Int.modEq_zero_iff_dvd.mp hL'.symm
    apply (hD.pow_right : IsCoprime V (D ^ 3)).dvd_of_dvd_mul_left
    rcases he with rfl | rfl
    · convert h using 1
      ring
    · convert dvd_neg.mp h using 1
      ring
  · right
    refine ⟨ht, ?_⟩
    have h0 : V ∣ 9 * A * L := by rw [hT, sq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have h1 : V ∣ 9 * ((2 * T - 9 * C) * A * ((2 * T - 9 * C) * L)) := by
      convert h0.mul_left ((2 * T - 9 * C) ^ 2) using 1
      ring
    have h2 := Int.modEq_zero_iff_dvd.mp
      (((hR.mul hL').mul_left 9).symm.trans (Int.modEq_zero_iff_dvd.mpr h1))
    apply (hD.pow_right : IsCoprime V (D ^ 6)).dvd_of_dvd_mul_left
    apply dvd_neg.mp
    rcases he with rfl | rfl <;> convert h2 using 1 <;> ring

private lemma sqFinalNonzero {D d T C : ℤ} (ho : Odd D)
    (hC : C = 3 * d ^ 2 - 6 * D ^ 3 * d + D ^ 6) : 4 * T - 9 * C ≠ 0 := by
  obtain ⟨v, hv⟩ := (ho.pow : Odd (D ^ 3))
  have hC' : C = 3 * (d - D ^ 3) ^ 2 - 2 * (D ^ 3) ^ 2 := by rw [hC]; ring
  rcases Int.even_or_odd (d - D ^ 3) with ⟨u, hu⟩ | ⟨u, hu⟩
  · have hd : C = 4 * (3 * u ^ 2 - 2 * v ^ 2 - 2 * v) - 2 := by
      rw [hC', hu, hv]
      ring
    omega
  · have hd : C = 4 * (3 * u ^ 2 + 3 * u - 2 * v ^ 2 - 2 * v) + 1 := by
      rw [hC', hu, hv]
      ring
    omega

private lemma sqDivSize {V H D k N d A : ℤ}
    (hs : H = V + 2 ∨ H = V - 2) (hv : 20 ≤ V) (hn : N = H * V - 1)
    (hD : 0 < D) (hk : 0 < k) (hku : k < D * V)
    (ha : 4 * k * (D * V - k) * (2 * D * V - k) = N * A)
    (hd : A + D ^ 2 * k = d * V) :
    0 < A ∧ A < 3 * D ^ 3 * V ∧ 0 < d ∧ d < 3 * D ^ 3 := by
  have hN : 2 * V ^ 2 < 3 * N := by
    rw [hn]
    rcases hs with h | h <;> rw [h] <;> nlinarith
  have hN0 : 0 < N := by nlinarith [sq_nonneg V]
  have hW : 0 < 2 * D * V - k := by linarith only [hku, hk]
  have ha0 : 0 < A := by
    apply pos_of_mul_pos_right _ hN0.le
    rw [← ha]
    exact mul_pos (mul_pos (by positivity) (by omega)) hW
  have hb : A + D ^ 2 * k < 3 * D ^ 3 * V := by
    have hu : 8 * k * (D * V - k) < 3 * D ^ 2 * N := by
      linarith only [sq_nonneg (D * V - 2 * k),
        mul_lt_mul_of_pos_left hN (show 0 < D ^ 2 by positivity)]
    apply lt_of_mul_lt_mul_right _ hN0.le
    linarith only [mul_lt_mul_of_pos_right hu hW, ha, show 0 < D ^ 2 * k * N by positivity]
  have hx : 0 < D ^ 2 * k := by positivity
  exact ⟨ha0, by omega, pos_of_mul_pos_left (by omega : 0 < d * V) (by omega),
    lt_of_mul_lt_mul_right (by omega : d * V < 3 * D ^ 3 * V) (by omega)⟩

private lemma sqDivBound {V D k e d A L T C : ℤ}
    (he : e = 1 ∨ e = -1) (hv : 20 ≤ V) (hD : 0 < D) (ho : Odd D)
    (hk : 0 < k) (hku : k < D * V) (ha : 0 < A) (hau : A < 3 * D ^ 3 * V)
    (hd : A + D ^ 2 * k = d * V) (hd0 : 0 < d) (hdu : d < 3 * D ^ 3)
    (hL : L = (3 * d - 2 * D ^ 3) * V - e * D ^ 3 - 2 * A)
    (hT : 9 * A * L = V ^ 2 * T)
    (hC : C = 3 * d ^ 2 - 6 * D ^ 3 * d + D ^ 6)
    (hdv : (T = 0 ∧ V ∣ 9 * C) ∨ (T ≠ 0 ∧ V ∣ 9 * T * (4 * T - 9 * C))) :
    V ≤ 507384 * D ^ 12 := by
  have hv0 : 0 < V := by omega
  have hL' : |L| ≤ 4 * D ^ 3 * V := by
    have hu := mul_lt_mul_of_pos_left hku (show 0 < D ^ 2 by positivity)
    have hu' := mul_lt_mul_of_pos_right hdu hv0
    have hw : D ^ 3 ≤ D ^ 3 * V := le_mul_of_one_le_right (by positivity) (by omega)
    have hw' : 0 < d * V := by positivity
    rw [abs_le]
    rcases he with h | h <;> rw [h] at hL <;> constructor <;>
      linarith only [ha, hau, hd, hL, hu, hu', hw, hw',
        show 0 < D ^ 2 * k by positivity, show 0 < D ^ 3 by positivity]
  have ht : |T| ≤ 108 * D ^ 6 := by
    have hx := congrArg abs hT
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos ha, abs_of_pos (by decide : (0 : ℤ) < 9),
      abs_of_pos (show 0 < V ^ 2 by positivity)] at hx
    apply le_of_mul_le_mul_left _ (show 0 < V ^ 2 by positivity)
    linarith only [hx, mul_le_mul hau.le hL' (abs_nonneg _) (by positivity)]
  have hc : |C| ≤ 10 * D ^ 6 := by
    have hp : 0 ≤ (d + D ^ 3) * (3 * D ^ 3 - d) := mul_nonneg (by positivity) (by omega)
    rw [abs_le]
    constructor <;> linarith only [hC, hp, sq_nonneg (d - D ^ 3), show 0 ≤ D ^ 6 by positivity]
  have hz := sqFinalNonzero (T := T) ho hC
  rcases hdv with ⟨ht0, hdv⟩ | ⟨ht0, hdv⟩
  · have hn : C ≠ 0 := by omega
    have h := Int.le_of_dvd (abs_pos.mpr (show 9 * C ≠ 0 by exact mul_ne_zero (by decide) hn))
      ((dvd_abs _ _).mpr hdv)
    rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 9)] at h
    have hh := pow_le_pow_right₀ (show 1 ≤ D by omega) (by decide : (6 : ℕ) ≤ 12)
    linarith only [h, hc, hh, show 0 < D ^ 12 by positivity]
  · have hn : 9 * T * (4 * T - 9 * C) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by decide) ht0) hz
    have h := Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr hdv)
    rw [abs_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 9)] at h
    have hw : |4 * T - 9 * C| ≤ 522 * D ^ 6 := by
      rw [abs_le] at hc ht ⊢
      constructor <;> omega
    linarith only [h, mul_le_mul ht hw (abs_nonneg _) (by positivity)]

private lemma sqCoMulti {V H D Q x : ℤ}
    (hs : H = V + 2 ∨ H = V - 2) (hv : Odd V) (hvl : 20 ≤ V)
    (hh : H = D * Q) (hD : 0 < D) (hQ : 0 < Q)
    (hx : 0 < x) (hxu : x < H * V) (hqx : Q ∣ x)
    (hV : V ∣ x * (x - 1) * (x + 1)) (h3 : V ∣ 3 * (x * (x - 1)))
    (hN : H * V - 1 ∣ x * (x - 1) * (x - 2)) : V ≤ 507384 * D ^ 12 := by
  obtain ⟨k, rfl⟩ := hqx
  have hk : 0 < k := pos_of_mul_pos_right hx hQ.le
  have hku : k < D * V := by
    apply lt_of_mul_lt_mul_left _ hQ.le
    rw [hh] at hxu
    linarith only [hxu]
  have ho : Odd D := by
    have h : Odd H := by
      rw [Int.odd_iff] at hv ⊢
      omega
    rw [hh] at h
    exact (Int.odd_mul.mp h).1
  have hcp : IsCoprime V D := by
    obtain ⟨a, b, h⟩ := sqDivNeighbors hv hs
    exact ⟨a, b * Q, by rw [hh] at h; linear_combination h⟩
  obtain ⟨e, he, hse⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ H = V + 2 * e := by
    rcases hs with hs | hs
    · exact ⟨1, by decide, by omega⟩
    · exact ⟨-1, by decide, by omega⟩
  obtain ⟨hz, A, d, ha, hd⟩ := sqFirstQuotient he hse hh hv rfl hV h3 hN
  obtain ⟨T, hT⟩ := sqSecondQuotient he hse hv rfl hz ha hd
  have hR := sqLinearRelation he hse (by omega) rfl ha hd hT rfl
  obtain ⟨ha0, hau, hd0, hdu⟩ := sqDivSize hs hvl rfl hD hk hku ha hd
  have hdv := sqFinalDivisor he hcp ha0 rfl hT hR
  exact sqDivBound he hvl hD ho hk hku ha0 hau hd hd0 hdu rfl hT rfl hdv

private lemma sqCoInt {n j X H D Q : ℤ}
    (hj : 3 < j) (hjn : 2 * j < n)
    (h1 : n - 1 ∣ 3 * (j * (j - 1))) (h2 : (n - 1) * (n - 2) ∣ j * (j - 1) * (j - 2))
    (hn : n = X ^ 2) (hxe : 2 ∣ X) (hX : 40 ≤ X)
    (hh : H = X - 1 ∨ H = X + 1) (hDQ : H = D * Q)
    (hD : 0 < D) (hQ : 0 < Q) (hqx : Q ∣ j ∨ Q ∣ n - j) :
    X < 2 ^ 19 * D ^ 12 := by
  let V := 2 * X - H
  have hs : H = V + 2 ∨ H = V - 2 := by unfold V; omega
  have hv : Odd V := by rw [Int.odd_iff]; unfold V; omega
  have hvl : 20 ≤ V := by unfold V; omega
  have hx : H * V = n - 1 := by
    unfold V
    rw [hn]
    rcases hh with h | h <;> rw [h] <;> ring
  have hV : V ∣ n - 1 := ⟨H, by linear_combination -hx⟩
  have hW : n - 1 ∣ j * (j - 1) * (j - 2) := (dvd_mul_right _ _).trans h2
  have hN : n - 2 ∣ j * (j - 1) * (j - 2) := (dvd_mul_left _ _).trans h2
  have hu : V ≤ 507384 * D ^ 12 := by
    rcases hqx with hq | hq
    · have hvj : n - 1 ∣ j * (j - 1) * (j + 1) := by
        convert dvd_add hW h1 using 1
        ring
      exact sqCoMulti hs hv hvl hDQ hD hQ (by omega) (by omega) hq
        (hV.trans hvj) (hV.trans h1) (by rwa [show H * V - 1 = n - 2 by omega])
    · have hNc : n - 2 ∣ (n - j) * (n - j - 1) * (n - j - 2) := by
        obtain ⟨k, hk⟩ := hN
        exact ⟨n * (n - 1) - 3 * j * (n - j) - k, by linear_combination -hk⟩
      have h1c : n - 1 ∣ 3 * ((n - j) * (n - j - 1)) := by
        obtain ⟨k, hk⟩ := h1
        exact ⟨k + 3 * (n - 2 * j), by linear_combination hk⟩
      have hvc : n - 1 ∣ (n - j) * (n - j - 1) * (n - j + 1) := by
        obtain ⟨k, hk⟩ := hW
        refine ⟨(n - j) ^ 2 + (n - j) * (1 - j) + (1 - j) ^ 2 - 1 - k, ?_⟩
        linear_combination -hk
      exact sqCoMulti hs hv hvl hDQ hD hQ (by omega) (by omega) hq
        (hV.trans hvc) (hV.trans h1c) (by rwa [show H * V - 1 = n - 2 by omega])
  have := show 0 < D ^ 12 by positivity
  unfold V at hu
  omega

/-- On a square row, a divisor of either neighbor of the root that has
a common residue on the column must leave a sufficiently large cofactor. -/
theorem i3_square_group {n j X D Q : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hn : n = X ^ 2) (hh : D * Q = X - 1 ∨ D * Q = X + 1)
    (hqx : Q ∣ j ∨ Q ∣ n - j) : X < 2 ^ 19 * D ^ 12 := by
  obtain ⟨h4, hlt, h1, h2⟩ := i3_constraints hj hjn hg
  have hu := Nat.le_of_dvd (show 0 < n by omega) (i3_two_power hj hjn hg)
  have hX : 40 ≤ X := by
    by_contra! h
    have := Nat.pow_le_pow_left (show X ≤ 39 by omega) 2
    omega
  have he : 2 ∣ X := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ X ^ 2 by omega)
  have hdq : 0 < D * Q := by omega
  have hD : 0 < D := Nat.pos_of_mul_pos_right hdq
  have hQ : 0 < Q := Nat.pos_of_mul_pos_left hdq
  have hh' : (↑D : ℤ) * Q = X - 1 ∨ (↑D : ℤ) * Q = X + 1 := by
    zify [show 1 ≤ X by omega] at hh
    exact hh
  zify [show j ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ n by omega, show 2 ≤ j by omega,
    show 1 ≤ j by omega] at hj hlt h1 h2 hn he hX hD hQ hqx ⊢
  exact sqCoInt hj hlt h1 h2 hn he hX hh' rfl hD hQ hqx

end Erdos699I3
