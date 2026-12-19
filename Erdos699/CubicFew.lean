module

public import Erdos699.CubicCount
public import Erdos699.CubicCover
public import Erdos699.CubicDifference

/-!
# Counting cubic rows using a fourth divided difference

For a fixed N ≤ 4 A^29 we count at most 16 A^7 rows with G < 16 A^7.
For larger G the integer C satisfies 64 C < A^8. Group the values of C by
the integer square root of 64 A^6 C. There are at most A^7 groups, and the
divided difference estimate puts at most four distinct C in each group.
The smooth factor N is a power of two or three times a power of two.
-/

@[expose] public section
namespace Erdos699I3
namespace Few
open Finset

private def box (A c : ℕ) : ℕ := Nat.sqrt (64 * A ^ 6 * c)

private theorem large {A G N X C q : ℕ} (_ha : 1 ≤ A) (hn : N ≤ 4 * A ^ 29)
    (hg : 16 * A ^ 7 ≤ G) (d : Cover.Data G N X C q) :
    64 * C * A ^ 21 < N ∧ 64 * C < A ^ 8 := by
  have h1 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hg 3)
  have h2 := d.size
  have h3 : 1024 * C * A ^ 21 < N := by linarith only [h1, h2]
  refine ⟨by linarith only [h3, Nat.zero_le (C * A ^ 21)], ?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a := A ^ 21)
  linarith only [h3, hn, Nat.zero_le (A ^ 29)]

private theorem in_range {A C : ℕ} (ha : 1 ≤ A) (hc : 64 * C < A ^ 8) :
    box A C < A ^ 7 := by
  apply Nat.sqrt_lt'.mpr
  calc
    _ = 64 * C * A ^ 6 := by ring
    _ < A ^ 8 * A ^ 6 := Nat.mul_lt_mul_of_pos_right hc (by positivity)
    _ = _ := by ring

private theorem lower {A C N : ℕ} (ha : 1 ≤ A) (_hc : 0 < C)
    (hd : 64 * C * A ^ 21 < N) (hs : 64 * C < A ^ 8) :
    2 ^ 60 * C ^ 11 < A ^ 42 * N ^ 2 := by
  apply Nat.lt_of_mul_lt_mul_right (a := A ^ 42)
  calc
    _ ≤ (64 * C) ^ 9 * (64 * C * A ^ 21) ^ 2 := by
      linarith only [Nat.zero_le (C ^ 11 * A ^ 42)]
    _ < (A ^ 8) ^ 9 * N ^ 2 := Nat.mul_lt_mul_of_le_of_lt
      (Nat.pow_le_pow_left hs.le 9) (Nat.pow_lt_pow_left hd (by decide)) (by positivity)
    _ = A ^ 72 * N ^ 2 := by ring
    _ ≤ A ^ 84 * N ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ha (by decide))
    _ = _ := by ring

private theorem width {A c d : ℕ} (ha : 1 ≤ A) (_hcd : c ≤ d)
    (he : box A c = box A d) : 64 * A ^ 6 * (d - c) ^ 2 ≤ 4 * c := by
  let D := 64 * A ^ 6
  have hD : 0 < D := by unfold D; positivity
  have ht : (D * c).sqrt = (D * d).sqrt := he
  have h1 := Nat.sqrt_le_add (D * d)
  rw [← ht] at h1
  have h2 := Nat.sqrt_le (D * c)
  have hu : D * (d - c) ≤ 2 * (D * c).sqrt := by
    rw [Nat.mul_sub]
    omega
  apply Nat.le_of_mul_le_mul_left _ hD
  change D * (D * (d - c) ^ 2) ≤ D * (4 * c)
  calc
    _ = (D * (d - c)) ^ 2 := by ring
    _ ≤ (2 * (D * c).sqrt) ^ 2 := Nat.pow_le_pow_left hu 2
    _ ≤ D * (4 * c) := by linarith only [Nat.sqrt_le' (D * c)]

private theorem upper {A N c d : ℕ} (ha : 1 ≤ A) (hn : N ≤ 4 * A ^ 29)
    (hc : 0 < c) (hs : 64 * c < A ^ 8) (hcd : c ≤ d) (he : box A c = box A d) :
    2 ^ 15 * (d - c) ^ 30 * N ^ 2 < c ^ 11 := by
  have hw := width ha hcd he
  have h1 := Nat.pow_le_pow_left hw 15
  have h2 := Nat.pow_le_pow_left hn 2
  have h3 := Nat.pow_le_pow_left (by omega : c ≤ A ^ 8) 4
  apply Nat.lt_of_mul_lt_mul_right (a := 64 ^ 15 * A ^ 90)
  calc
    _ = 2 ^ 15 * ((64 * A ^ 6 * (d - c) ^ 2) ^ 15 * N ^ 2) := by ring
    _ ≤ 2 ^ 15 * ((4 * c) ^ 15 * (4 * A ^ 29) ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    _ = (2 ^ 15 * 4 ^ 17 * c ^ 11 * A ^ 58) * c ^ 4 := by ring
    _ ≤ (2 ^ 15 * 4 ^ 17 * c ^ 11 * A ^ 58) * (A ^ 8) ^ 4 :=
      Nat.mul_le_mul_left _ h3
    _ < _ := by linarith only [show 0 < c ^ 11 * A ^ 90 by positivity]

private def At (N n : ℕ) : Prop :=
  ∃ G X C q, n = G * N ∧ Cover.Data G N X C q

private def Inside (A N t n : ℕ) : Prop :=
  ∃ G X C q, n = G * N ∧ 16 * A ^ 7 ≤ G ∧ Cover.Data G N X C q ∧ box A C = t

private theorem four {A N t : ℕ} (ha : 1 ≤ A) (hn : N ≤ 4 * A ^ 29)
    (S : Finset ℕ) (hs : ∀ n ∈ S, Inside A N t n) : S.card ≤ 4 := by
  classical
  have hw (n : ↥S) : ∃ G X C q, n.val = G * N ∧ 16 * A ^ 7 ≤ G ∧
      Cover.Data G N X C q ∧ box A C = t := hs _ n.property
  choose G X C q h using hw
  have hlarge (n : ↥S) : 3 ≤ G n := by
    have := (h n).2.1
    have := Nat.pow_le_pow_left ha 7
    omega
  have hinj : Function.Injective C := by
    intro n m he
    have hm := (h m).2.2.1
    rw [← he] at hm
    have hG := Cover.unique (hlarge n) (hlarge m) (h n).2.2.1 hm
    apply Subtype.ext
    rw [(h n).1, (h m).1, hG]
  let D := (univ : Finset ↥S).image C
  have hD : D.card = S.card := by
    unfold D
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe]
  by_contra! hgt
  obtain ⟨U, hu, hu5⟩ := exists_subset_card_eq (by omega : 5 ≤ D.card)
  let f : Fin 5 ↪o ℕ := U.orderEmbOfFin hu5
  have hmem (i : Fin 5) : ∃ n : ↥S, C n = f i := by
    obtain ⟨n, -, he⟩ := mem_image.mp (hu (U.orderEmbOfFin_mem hu5 i))
    exact ⟨n, he⟩
  choose s hs' using hmem
  have hy (i : Fin 5) : Cover.Data (G (s i)) N (X (s i)) (f i) (q (s i)) := by
    rw [← hs']
    exact (h (s i)).2.2.1
  have hbox (i : Fin 5) : box A (f i) = t := by rw [← hs']; exact (h (s i)).2.2.2
  have hl (i : Fin 5) := large ha hn (h (s i)).2.1 (hy i)
  refine i3_no_five f (fun i => X (s i)) ha (hy 0).npos (hy 0).cpos f.strictMono
    (lower ha (hy 4).cpos (hl 4).1 (hl 4).2)
    (upper ha hn (hy 0).cpos (hl 0).2 (f.monotone (by decide)) ((hbox 0).trans (hbox 4).symm))
    (fun i => ?_) (fun i => ?_)
  · have := (hy i).eqn
    omega
  · exact (hy i).remainder (by have := (h (s i)).2.1; omega)

private theorem fixed {A N : ℕ} (ha : 1 ≤ A) (hn : N ≤ 4 * A ^ 29)
    (S : Finset ℕ) (hs : ∀ n ∈ S, At N n) : S.card ≤ 20 * A ^ 7 := by
  classical
  let small := (range (16 * A ^ 7)).image (fun G => G * N)
  let B := fun t => S.filter (Inside A N t)
  have hsmall : small.card ≤ 16 * A ^ 7 := card_image_le.trans (le_of_eq (card_range _))
  have hbig : ((range (A ^ 7)).biUnion B).card ≤ A ^ 7 * 4 := by
    simpa only [card_range] using card_biUnion_le_card_mul (range (A ^ 7)) B 4 (by
      intro t _
      exact four ha hn (B t) (fun n h => (mem_filter.mp h).2))
  have hsub : S ⊆ small ∪ (range (A ^ 7)).biUnion B := by
    intro n hm
    obtain ⟨G, X, C, q, he, d⟩ := hs n hm
    rcases lt_or_ge G (16 * A ^ 7) with hlt | hge
    · exact mem_union_left _ (mem_image.mpr ⟨G, mem_range.mpr hlt, he.symm⟩)
    have hc := in_range ha (large ha hn hge d).2
    exact mem_union_right _ (mem_biUnion.mpr ⟨box A C, mem_range.mpr hc,
      mem_filter.mpr ⟨hm, G, X, C, q, he, hge, d, rfl⟩⟩)
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

private def Layer (h n : ℕ) : Prop := At (2 ^ h) n ∨ At (3 * 2 ^ h) n

private theorem layer_of_bad {n : ℕ} (h : CubicBad n) : ∃ e, Layer e n := by
  obtain ⟨j, hj, hjn, hbad⟩ := h
  have hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2 := by
    intro p hp hd
    have := hp.two_le
    by_contra hne
    exact hbad ⟨p, hp, by omega, hd⟩
  obtain ⟨N, X, C, q, hn, hd, -, -, d⟩ := i3_cover_profile hj (by omega) hg
  obtain ⟨e, u, ho, hu⟩ := Nat.exists_eq_two_pow_mul_odd d.npos.ne'
  have hud : u ∣ N := hu ▸ Nat.dvd_mul_left _ _
  have h3 := ((Nat.coprime_two_right.mpr ho).pow_right _).dvd_of_dvd_mul_right (hud.trans hd)
  have hle := Nat.le_of_dvd (by decide : 0 < 3) h3
  have hut := Nat.odd_iff.mp ho
  have hAt : At N n := ⟨_, X, C, q, hn, d⟩
  refine ⟨e, ?_⟩
  rcases (show u = 1 ∨ u = 3 by omega) with rfl | rfl
  · left
    simpa [hu] using hAt
  · right
    simpa [hu, mul_comm (2 ^ e) 3] using hAt

private theorem layer_card {A h : ℕ} (ha : 1 ≤ A) (hh : 2 ^ h ≤ A ^ 29)
    (S : Finset ℕ) (hs : ∀ n ∈ S, Layer h n) : S.card ≤ 40 * A ^ 7 := by
  classical
  let T := S.filter (At (2 ^ h))
  let U := S.filter (At (3 * 2 ^ h))
  have ht := fixed ha (show 2 ^ h ≤ 4 * A ^ 29 by omega) T
    (fun _ h => (mem_filter.mp h).2)
  have hu := fixed ha (show 3 * 2 ^ h ≤ 4 * A ^ 29 by omega) U
    (fun _ h => (mem_filter.mp h).2)
  have hsub : S ⊆ T ∪ U := by
    intro n hn
    exact (hs n hn).elim (fun ht => mem_union_left _ (mem_filter.mpr ⟨hn, ht⟩))
      (fun hu => mem_union_right _ (mem_filter.mpr ⟨hn, hu⟩))
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

private def Low (k n : ℕ) : Prop := ∃ h < 29 * k, Layer h n

private theorem low_card (k : ℕ) (S : Finset ℕ)
    (hs : ∀ n ∈ S, Low k n) : S.card + 1170 ≤ 1170 * 2 ^ (7 * k) := by
  classical
  induction k generalizing S with
  | zero =>
    have he : S = ∅ := eq_empty_of_forall_notMem fun n hn => by
      obtain ⟨h, hh, -⟩ := hs n hn
      omega
    simp [he]
  | succ k ih =>
    let T := S.filter (Low k)
    let B := fun r : ℕ => S.filter (Layer (29 * k + r))
    have ht := ih T fun _ hn => (mem_filter.mp hn).2
    have hb : ((range 29).biUnion B).card ≤ 29 * (40 * (2 ^ (k + 1)) ^ 7) := by
      simpa only [card_range] using card_biUnion_le_card_mul (range 29) B
        (40 * (2 ^ (k + 1)) ^ 7) (by
          intro r hr
          have hlt := mem_range.mp hr
          have hp : 2 ^ (29 * k + r) ≤ (2 ^ (k + 1)) ^ 29 := by
            rw [← pow_mul]
            exact Nat.pow_le_pow_right (by decide) (by omega)
          apply layer_card (show 0 < 2 ^ (k + 1) by positivity) hp
          exact fun _ h => (mem_filter.mp h).2)
    have hsub : S ⊆ T ∪ (range 29).biUnion B := by
      intro n hn
      obtain ⟨h, hh, hv⟩ := hs n hn
      by_cases hl : h < 29 * k
      · exact mem_union_left _ (mem_filter.mpr ⟨hn, h, hl, hv⟩)
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨h - 29 * k, mem_range.mpr (by omega), mem_filter.mpr ⟨hn, ?_⟩⟩
      rw [Nat.add_sub_of_le (by omega : 29 * k ≤ h)]
      exact hv
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [← pow_mul, mul_comm (k + 1) 7, Nat.mul_succ, pow_add] at hb
    rw [Nat.mul_succ, pow_add]
    omega

end Few

open Few Finset in
/-- A fourth divided difference gives the row exponent 7/36. This counts a
row only once regardless of how many failing columns it might contain. -/
theorem Counting.cubic_count_improved (k : ℕ) (S : Finset ℕ)
    (hs : ∀ n ∈ S, n ≤ 2 ^ (36 * k) ∧ CubicBad n) :
    S.card + 1170 ≤ 1171 * 2 ^ (7 * k) := by
  classical
  let T := S.filter (Low k)
  let U := (Icc 1 (2 ^ (7 * k))).image fun v => 2 ^ (29 * k) * v
  have ht := low_card k T fun _ h => (mem_filter.mp h).2
  have hu : U.card ≤ 2 ^ (7 * k) := by
    refine card_image_le.trans ?_
    rw [Nat.card_Icc]
    omega
  have hsub : S ⊆ T ∪ U := by
    intro n hn
    obtain ⟨hl, hb⟩ := hs n hn
    obtain ⟨h, he⟩ := layer_of_bad hb
    rcases lt_or_ge h (29 * k) with hh | hh
    · exact mem_union_left _ (mem_filter.mpr ⟨hn, h, hh, he⟩)
    have h2 : 2 ^ h ∣ n := by
      rcases he with ⟨G, X, C, q, hn', -⟩ | ⟨G, X, C, q, hn', -⟩
      · rw [hn']; exact Nat.dvd_mul_left _ _
      · rw [hn']; exact (Nat.dvd_mul_left _ _).mul_left _
    obtain ⟨v, hv⟩ := (Nat.pow_dvd_pow 2 hh).trans h2
    have hnpos : 0 < n := by obtain ⟨j, hj, hjn, -⟩ := hb; omega
    apply mem_union_right
    apply mem_image.mpr
    refine ⟨v, mem_Icc.mpr ⟨?_, ?_⟩, hv.symm⟩
    · exact Nat.pos_of_mul_pos_left (by rwa [← hv] : 0 < 2 ^ (29 * k) * v)
    · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ (29 * k))
      rw [← hv, ← pow_add, show 29 * k + 7 * k = 36 * k by omega]
      exact hl
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

end Erdos699I3
