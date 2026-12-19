module

public import Erdos699.CubicValuation

/-!
# The two neighbors of the square root at index three

For a bad cubic pair with row `n = δ X²` (`δ = 1` or `2`), neither
`X - 1` nor `X + 1` can have just one label `r` with `0 ≤ r ≤ δ`.
The twice-square conclusion is also in the Foundation-0 cubic note.
The argument below handles the square case via a small multiple of the
other neighbor and proves both cases without any additional search.
-/

@[expose] public section
namespace Erdos699I3

private lemma squareRootCoprime {V H : ℤ} (hv : Odd V)
    (hs : H = V + 2 ∨ H = V - 2) : IsCoprime V H := by
  obtain ⟨u, hu⟩ := hv
  rcases hs with h | h
  · exact ⟨u + 1, -u, by rw [h]; linear_combination hu⟩
  · exact ⟨1 - u, u, by rw [h]; linear_combination hu⟩

private lemma squareRootOddTwo {V : ℤ} (hv : Odd V) : IsCoprime V 2 := by
  obtain ⟨u, hu⟩ := hv
  exact ⟨1, -u, by linear_combination hu⟩

private lemma squareRootDivision {V H k N : ℤ} (hs : H = V + 2 ∨ H = V - 2)
    (hv : Odd V) (hn : N = H * V - 1)
    (hV : V ∣ H * k * (H * k - 1) * (H * k + 1))
    (hN : N ∣ H * k * (H * k - 1) * (H * k - 2)) :
    ∃ b : ℤ, k * (V - k) * (2 * V - k) = N * b ∧ V ∣ 4 * b + k := by
  have h0 : k ≡ V * (H * k) [ZMOD N] :=
    Int.modEq_iff_dvd.mpr ⟨k, by rw [hn]; ring⟩
  have hd : N ∣ k * (V - k) * (2 * V - k) := by
    apply Int.modEq_zero_iff_dvd.mp
    apply ((h0.mul ((Int.ModEq.refl V).sub h0)).mul ((Int.ModEq.refl (2 * V)).sub h0)).trans
    apply Int.modEq_zero_iff_dvd.mpr
    convert hN.mul_left (V ^ 3) using 1
    ring
  obtain ⟨b, hb⟩ := hd
  have ht : V ∣ k * (H ^ 2 * k ^ 2 - 1) := by
    apply (squareRootCoprime hv hs).dvd_of_dvd_mul_left
    convert hV using 1
    ring
  obtain ⟨u, hu⟩ := ht
  have hw : V ∣ k * (4 * k ^ 2 - 1) := by
    rcases hs with hs | hs <;> rw [hs] at hu
    · exact ⟨u - k ^ 3 * (V + 4), by linear_combination hu⟩
    · exact ⟨u - k ^ 3 * (V - 4), by linear_combination hu⟩
  obtain ⟨w, hw⟩ := hw
  refine ⟨b, hb, 4 * (H * b - 2 * k * V + 3 * k ^ 2) - w, ?_⟩
  rw [hn] at hb
  linear_combination 4 * hb - hw

private lemma squareRootNoSingle {V H x : ℤ} (hs : H = V + 2 ∨ H = V - 2)
    (hv : Odd V) (hvl : 20 ≤ V)
    (h4 : 4 ∣ H * V + 1) (hx : 0 < x) (hxu : x < H * V)
    (hV : V ∣ x * (x - 1) * (x + 1)) (hN : H * V - 1 ∣ x * (x - 1) * (x - 2)) :
    ¬ H ∣ x := by
  rintro ⟨k, rfl⟩
  let N := H * V - 1
  have hh : 0 < H := by omega
  have hk : 0 < k := pos_of_mul_pos_right hx hh.le
  have hkv := lt_of_mul_lt_mul_left hxu hh.le
  have hN' : 2 * V ^ 2 < 3 * N := by
    unfold N
    rcases hs with h | h <;> rw [h] <;> nlinarith
  have hN0 : 0 < N := by nlinarith [sq_nonneg V]
  obtain ⟨b, hb, d, hd⟩ := squareRootDivision (N := N) hs hv rfl hV hN
  have hb0 : 0 < b := pos_of_mul_pos_right (hb ▸ mul_pos (mul_pos hk (by omega : 0 < V - k))
    (by omega : 0 < 2 * V - k)) hN0.le
  have hbound : 4 * b + k < 3 * V := by
    have hu : 8 * k * (V - k) < 3 * N := by
      linarith only [sq_nonneg (V - 2 * k), hN']
    apply lt_of_mul_lt_mul_right _ hN0.le
    linarith only [mul_lt_mul_of_pos_right hu (show 0 < 2 * V - k by omega), hb, mul_pos hk hN0]
  have hd' : 0 < d := pos_of_mul_pos_right (by omega : 0 < V * d) (by omega)
  have hd'' : d < 3 := by
    apply lt_of_mul_lt_mul_left _ (by omega : 0 ≤ V)
    omega
  have hdiv : 4 ∣ N := by
    rcases (show d = 1 ∨ d = 2 by omega) with h | h <;> rw [h] at hd
    · refine ⟨k * (2 * V - k), ?_⟩
      apply mul_left_cancel₀ (by omega : V - k ≠ 0)
      linear_combination -4 * hb - N * hd
    · refine ⟨k * (V - k), ?_⟩
      apply mul_left_cancel₀ (by omega : 2 * V - k ≠ 0)
      linear_combination -4 * hb - N * hd
  unfold N at hdiv
  omega

private lemma twiceSquareQuotient {V H k b : ℤ} (hs : H = V + 2 ∨ H = V - 2)
    (hv : Odd V) (hvl : 300 ≤ V)
    (hk : 0 < k) (hku : k < 2 * V)
    (hb : k * (k + 2 * V) = (2 * H * V + 1) * b)
    (hV : V ∣ H * k * (H * k - 1) * (H * k - 2)) :
    b = 1 ∧ V ∣ (H * k) ^ 2 - 4 := by
  have hN : 8 * V ^ 2 < 5 * (2 * H * V + 1) := by
    rcases hs with h | h <;> rw [h] <;> nlinarith
  have hN0 : 0 < 2 * H * V + 1 := by nlinarith [sq_nonneg V]
  have hb0 : 0 < b := pos_of_mul_pos_right
    (hb ▸ mul_pos hk (show 0 < k + 2 * V by omega)) hN0.le
  have hb5 : b < 5 := by
    apply lt_of_mul_lt_mul_left _ hN0.le
    linarith only [hN, hb, mul_pos (show 0 < 2 * V - k by omega) (show 0 < k + 4 * V by omega)]
  have he : 4 * b ≡ (H * k) ^ 2 [ZMOD V] := by
    apply Int.modEq_iff_dvd.mpr
    rcases hs with hs | hs <;> rw [hs] at hb ⊢
    · refine ⟨(V + 4) * k ^ 2 + 4 * (2 * (V + 2) * b - 2 * k), ?_⟩
      linear_combination 4 * hb
    · refine ⟨(V - 4) * k ^ 2 + 4 * (2 * (V - 2) * b - 2 * k), ?_⟩
      linear_combination 4 * hb
  have hd : V ∣ b * (4 * b - 1) * (b - 1) := by
    apply ((squareRootOddTwo hv).pow_right : IsCoprime V (2 ^ 4)).dvd_of_dvd_mul_left
    rw [show 2 ^ 4 * (b * (4 * b - 1) * (b - 1)) =
        4 * b * (4 * b - 1) * (4 * b - 4) by ring]
    apply Int.modEq_zero_iff_dvd.mp
    apply ((he.mul (he.sub_right 1)).mul (he.sub_right 4)).trans
    apply Int.modEq_zero_iff_dvd.mpr
    convert hV.mul_right (H * k * (H * k + 1) * (H * k + 2)) using 1
    ring
  have hb1 : b = 1 := by
    by_contra! h
    have hx : 0 < b * (4 * b - 1) * (b - 1) :=
      mul_pos (mul_pos hb0 (by omega)) (by omega)
    have hh := Int.le_of_dvd hx hd
    interval_cases b <;> norm_num at hh <;> omega
  refine ⟨hb1, ?_⟩
  rw [hb1, mul_one] at he
  exact Int.modEq_iff_dvd.mp he

private lemma twiceSquareLift {V H k e : ℤ} (he : e = 1 ∨ e = -1)
    (hs : H = V + 2 * e) (hvl : 300 ≤ V)
    (hk : 0 < k) (hku : k < 2 * V)
    (hb : k * (k + 2 * V) = 2 * H * V + 1)
    (hV : V ∣ H * k * (H * k - 1) * (H * k - 2))
    (hv : V ∣ (H * k) ^ 2 - 4) : False := by
  have hm : V ∣ 6 * (H * k - 2) := by
    convert dvd_sub hV (hv.mul_right (H * k - 3)) using 1
    ring
  obtain ⟨q, hq⟩ := hm
  have hw : V ∣ 12 * (k - e) := by
    refine ⟨e * (q - 6 * k), ?_⟩
    rcases he with rfl | rfl <;> rw [hs] at hq
    · linear_combination hq
    · linear_combination -hq
  obtain ⟨d, hd⟩ := hw
  have hd0 : 0 ≤ d := by
    apply nonneg_of_mul_nonneg_right (by omega : 0 ≤ V * d) (by omega : 0 < V)
  have hd24 : d ≤ 24 := by
    apply le_of_mul_le_mul_left _ (by omega : 0 < V)
    omega
  have hp : (V * d + 12 * e) * (V * d + 12 * e + 24 * V) = 144 * (2 * H * V + 1) := by
    rw [← hd]
    linear_combination 144 * hb
  have hr : (d ^ 2 + 24 * d - 288) * V = 24 * (12 - d) * e := by
    apply mul_left_cancel₀ (by omega : V ≠ 0)
    rcases he with rfl | rfl <;> rw [hs] at hp <;> linear_combination hp
  have h12 : d = 12 := by
    by_contra! hne
    have hpos : 0 < |24 * (12 - d) * e| := by
      apply abs_pos.mpr
      rcases he with rfl | rfl <;> omega
    have hdv : V ∣ 24 * (12 - d) * e := ⟨_, hr.symm.trans (mul_comm _ _)⟩
    have hu := Int.le_of_dvd hpos ((dvd_abs _ _).mpr hdv)
    have hbnd : |24 * (12 - d) * e| ≤ 288 := by
      apply abs_le.mpr
      rcases he with rfl | rfl <;> omega
    omega
  rw [h12] at hr
  linarith

private lemma twiceSquareNoOuter {V H x : ℤ} (hs : H = V + 2 ∨ H = V - 2)
    (hv : Odd V) (hvl : 300 ≤ V)
    (hx : 0 < x) (hxu : x < 2 * H * V)
    (hV : V ∣ x * (x - 1) * (x - 2)) (hN : 2 * H * V + 1 ∣ x * (x - 1)) :
    ¬ H ∣ x := by
  rintro ⟨k, rfl⟩
  have hh : 0 < H := by omega
  have hk : 0 < k := pos_of_mul_pos_right hx hh.le
  have hkv : k < 2 * V := by
    apply lt_of_mul_lt_mul_left _ hh.le
    linarith only [hxu]
  have h0 : k ≡ -(2 * V) * (H * k) [ZMOD 2 * H * V + 1] :=
    Int.modEq_iff_dvd.mpr ⟨-k, by ring⟩
  have hd : 2 * H * V + 1 ∣ k * (k + 2 * V) := by
    apply Int.modEq_zero_iff_dvd.mp
    apply (h0.mul (h0.add_right (2 * V))).trans
    apply Int.modEq_zero_iff_dvd.mpr
    convert hN.mul_left ((2 * V) ^ 2) using 1
    ring
  obtain ⟨b, hb⟩ := hd
  obtain ⟨hb1, hv'⟩ := twiceSquareQuotient hs hv hvl hk hkv hb hV
  rw [hb1, mul_one] at hb
  rcases hs with hs | hs
  · exact twiceSquareLift (e := 1) (by decide) (by omega) hvl hk hkv hb hV hv'
  · exact twiceSquareLift (e := -1) (by decide) (by omega) hvl hk hkv hb hV hv'

private lemma twiceSquareNoMiddle {V H j : ℤ} (hs : H = V + 2 ∨ H = V - 2)
    (hvl : 300 ≤ V) (hj : 3 < j) (hju : j - 1 < H * V)
    (hN : 2 * H * V + 1 ∣ j * (j - 1)) : ¬ H ∣ j - 1 := by
  rintro ⟨k, hk⟩
  have hh : 0 < H := by omega
  have hkp : 0 < k := pos_of_mul_pos_right (by omega : 0 < H * k) hh.le
  have hkv : k < V := lt_of_mul_lt_mul_left (by omega : H * k < H * V) hh.le
  have h0 : k ≡ -(2 * V) * (j - 1) [ZMOD 2 * H * V + 1] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-k, by rw [hk]; ring⟩
  have hd : 2 * H * V + 1 ∣ k * (2 * V - k) := by
    apply Int.modEq_zero_iff_dvd.mp
    apply (h0.mul ((Int.ModEq.refl (2 * V)).sub h0)).trans
    apply Int.modEq_zero_iff_dvd.mpr
    convert hN.mul_left (-((2 * V) ^ 2)) using 1
    ring
  have hl := Int.le_of_dvd (mul_pos hkp (by omega : 0 < 2 * V - k)) hd
  rcases hs with hs | hs <;> rw [hs] at hl <;> nlinarith [sq_nonneg (V - k)]

private lemma twiceSquareOddThree (X : ℤ) : IsCoprime (2 * X ^ 2 - 1) 3 := by
  have hh : X ≡ 0 [ZMOD 3] ∨ X ≡ 1 [ZMOD 3] ∨ X ≡ 2 [ZMOD 3] := by
    unfold Int.ModEq
    omega
  rcases hh with h | h | h
  · have h1 : 2 * X ^ 2 - 1 ≡ -1 [ZMOD 3] :=
      (((h.pow 2).mul_left 2).sub_right 1).trans (by decide)
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h1
    exact ⟨-1, -k, by linarith⟩
  · have h1 : 2 * X ^ 2 - 1 ≡ 1 [ZMOD 3] :=
      (((h.pow 2).mul_left 2).sub_right 1).trans (by decide)
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h1
    exact ⟨1, k, by linarith⟩
  · have h1 : 2 * X ^ 2 - 1 ≡ 1 [ZMOD 3] :=
      (((h.pow 2).mul_left 2).sub_right 1).trans (by decide)
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h1
    exact ⟨1, k, by linarith⟩

private lemma squareLabelsInt {n j X H δ r : ℤ} (hj : 3 < j) (hjn : 2 * j < n)
    (h4 : 4 ∣ n) (h1 : n - 1 ∣ 3 * (j * (j - 1)))
    (h2 : (n - 1) * (n - 2) ∣ j * (j - 1) * (j - 2))
    (hX : 350 ≤ X) (he : 2 ∣ X) (hδ : δ = 1 ∨ δ = 2) (hn : n = δ * X ^ 2)
    (hh : H = X - 1 ∨ H = X + 1) (hr0 : 0 ≤ r) (hr : r ≤ δ) : ¬ H ∣ j - r := by
  let V := 2 * X - H
  have hs : H = V + 2 ∨ H = V - 2 := by unfold V; omega
  have hv : Odd V := by rw [Int.odd_iff]; unfold V; omega
  have hvl : 300 ≤ V := by unfold V; omega
  have hx : H * V = X ^ 2 - 1 := by
    unfold V
    rcases hh with h | h <;> rw [h] <;> ring
  have hN : n - 2 ∣ j * (j - 1) * (j - 2) := (dvd_mul_left _ _).trans h2
  have hNc : n - 2 ∣ (n - j) * (n - j - 1) * (n - j - 2) := by
    obtain ⟨k, hk⟩ := hN
    exact ⟨n * (n - 1) - 3 * j * (n - j) - k, by linear_combination -hk⟩
  have hH : H ∣ n - δ := ⟨δ * V, by linear_combination hn - δ * hx⟩
  have hV : V ∣ n - δ := ⟨δ * H, by linear_combination hn - δ * hx⟩
  intro hd
  rcases hδ with rfl | rfl
  · have hW : n - 1 ∣ j * (j - 1) * (j - 2) := (dvd_mul_right _ _).trans h2
    have hN' : H * V - 1 = n - 2 := by linarith only [hn, hx]
    have h4' : 4 ∣ H * V + 1 := by rwa [show H * V + 1 = n by linarith only [hn, hx]]
    rw [← hN'] at hN hNc
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · have hvj : n - 1 ∣ j * (j - 1) * (j + 1) := by
        convert dvd_add hW h1 using 1
        ring
      rw [sub_zero] at hd
      exact squareRootNoSingle hs hv (by omega) h4' (by omega) (by omega) (hV.trans hvj) hN hd
    · have hvc : n - 1 ∣ (n - j) * (n - j - 1) * (n - j + 1) := by
        obtain ⟨k, hk⟩ := hW
        refine ⟨(n - j) ^ 2 + (n - j) * (1 - j) + (1 - j) ^ 2 - 1 - k, ?_⟩
        linear_combination -hk
      have hdc : H ∣ n - j := by
        convert dvd_sub hH hd using 1
        ring
      exact squareRootNoSingle hs hv (by omega) h4' (by omega) (by omega) (hV.trans hvc) hNc hdc
  · have h3 : IsCoprime (n - 1) 3 := by rw [hn]; exact twiceSquareOddThree X
    have hw : n - 1 ∣ j * (j - 1) := h3.dvd_of_dvd_mul_left h1
    have hwc : n - 1 ∣ (n - j) * (n - j - 1) := by
      obtain ⟨k, hk⟩ := hw
      exact ⟨k + n - 2 * j, by linear_combination hk⟩
    have hh' : 2 * H * V + 1 = n - 1 := by linarith only [hn, hx]
    have hu : 2 * (H * V) = n - 2 := by linarith only [hn, hx]
    rw [← hh'] at hw hwc
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · rw [sub_zero] at hd
      exact twiceSquareNoOuter hs hv hvl (by omega) (by omega) (hV.trans hN) hw hd
    · exact twiceSquareNoMiddle hs hvl hj (by omega) hw hd
    · have hdc : H ∣ n - j := by
        convert dvd_sub hH hd using 1
        ring
      exact twiceSquareNoOuter hs hv hvl (by omega) (by omega) (hV.trans hNc) hwc hdc

private lemma squareNeighborData {n j X δ : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hδ : δ = 1 ∨ δ = 2) (hn : n = δ * X ^ 2) : 350 ≤ X ∧ 2 ∣ X := by
  have hu := Nat.le_of_dvd (show 0 < n by omega) (i3_two_power hj hjn hg)
  have h4 := (i3_constraints hj hjn hg).1
  constructor
  · by_contra! h
    have := Nat.pow_le_pow_left (show X ≤ 349 by omega) 2
    rcases hδ with rfl | rfl <;> omega
  · have h : 2 ∣ X ^ 2 := by rw [hn] at h4; rcases hδ with rfl | rfl <;> omega
    exact Nat.prime_two.dvd_of_dvd_pow h

/-- Neither neighbor of the root can be wholly assigned to one of the
residues allowed by the no-carry condition. The neighbor need not be prime. -/
theorem i3_square_labels {n j X H δ : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hδ : δ = 1 ∨ δ = 2) (hn : n = δ * X ^ 2) (hh : H = X - 1 ∨ H = X + 1) :
    ∀ r : ℕ, r ≤ δ → ¬ H ∣ j - r := by
  obtain ⟨h4, hlt, h1, h2⟩ := i3_constraints hj hjn hg
  obtain ⟨hX, he⟩ := squareNeighborData hj hjn hg hδ hn
  intro r hr hbad
  have hhz : (H : ℤ) = X - 1 ∨ (H : ℤ) = X + 1 := by omega
  have hδz : (δ : ℤ) = 1 ∨ (δ : ℤ) = 2 := by omega
  zify [show 2 ≤ n by omega, show 1 ≤ n by omega, show 2 ≤ j by omega,
    show 1 ≤ j by omega, show r ≤ j by omega] at h4 hlt h1 h2 hX he hn hj hr hbad
  exact squareLabelsInt hj hlt h4 h1 h2 hX he hδz hn hhz (by omega) hr hbad

/-- The original prime threshold holds at index three whenever the row is
a square or twice a square and either neighbor of the root is a prime power. -/
theorem i3_square_neighbor {n j X δ p k : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hδ : δ = 1 ∨ δ = 2) (hn : n = δ * X ^ 2) (hp : p.Prime)
    (hh : p ^ k = X - 1 ∨ p ^ k = X + 1) :
    ∃ r : ℕ, r.Prime ∧ 3 ≤ r ∧ r ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra h
  have hg : ∀ r : ℕ, r.Prime → r ∣ Nat.gcd (n.choose 3) (n.choose j) → r = 2 := by
    intro r hr hd
    have := hr.two_le
    by_contra hne
    exact h ⟨r, hr, by omega, hd⟩
  obtain ⟨hX, he⟩ := squareNeighborData hj hjn hg hδ hn
  have hq : 300 ≤ p ^ k := by omega
  have hk : 0 < k := by by_contra! hk; rw [show k = 0 by omega, pow_zero] at hq; omega
  have hQ : p ^ k ∣ n - δ := by
    have h : n - δ = δ * ((X - 1) * (X + 1)) := by
      zify [show δ ≤ n by omega, show 1 ≤ X by omega] at hn ⊢
      linear_combination hn
    rw [h]
    apply dvd_mul_of_dvd_right
    rcases hh with hh | hh <;> rw [hh]
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  have hd := Nat.dvd_of_pow_dvd hk hQ
  have hne : p ≠ 2 := by
    rintro rfl
    have ht : 2 ∣ 2 ^ k := dvd_pow_self 2 hk.ne'
    omega
  have hv : 5 ≤ p ∨ p = 3 ∧ 9 ∣ n - δ := by
    rcases hp.eq_two_or_odd with h | h
    · contradiction
    have := hp.two_le
    by_cases hc : p = 3
    · have hk2 : 2 ≤ k := by
        by_contra! hl
        rw [show k = 1 by omega, pow_one, hc] at hq
        omega
      refine Or.inr ⟨hc, ?_⟩
      rw [hc] at hQ
      exact (Nat.pow_dvd_pow 3 hk2).trans hQ
    · omega
  have hact := prime_dvd_choose_three hp (by omega) (by omega) hd hv
  have hnd : ¬ p ∣ n.choose j := fun h => hne (hg p hp (Nat.dvd_gcd hact h))
  have hdig := digit_lemma hp (by omega) (by omega) hQ (by omega) hnd
  exact i3_square_labels hj hjn hg hδ hn hh (j % p ^ k) hdig (Nat.dvd_sub_mod j)

end Erdos699I3
