module

public import Erdos699.CubicCount
public import Erdos699.CubicMinorBounds
public import Erdos699.CubicMinorDifference

/-!
# A two-scale bound for exceptional cubic rows

At fixed N ≤ 4 A^21 we count the G < 1024 A^5 directly. For larger G,
21 distinct C in one interval would give six separated points by
taking every fourth point. A fourth divided difference bounds their
minimum spacing from below, and an interpolation minor excludes
the six points together.
-/

@[expose] public section
namespace Erdos699I3
namespace Fine
open Finset

private def At (N n : ℕ) : Prop :=
  ∃ G X C q, n = G * N ∧ Cover.Data G N X C q

private def Inside (A N t n : ℕ) : Prop :=
  ∃ G X C q, n = G * N ∧ 1024 * A ^ 5 ≤ G ∧ Cover.Data G N X C q ∧ box A C = t

private theorem twenty {A N t : ℕ} (ha : 1 ≤ A) (hn : N ≤ 4 * A ^ 21)
    (S : Finset ℕ) (hs : ∀ n ∈ S, Inside A N t n) : S.card ≤ 20 := by
  classical
  have hw (n : ↥S) : ∃ G X C q, n.val = G * N ∧ 1024 * A ^ 5 ≤ G ∧
      Cover.Data G N X C q ∧ box A C = t := hs _ n.property
  choose G X C q h using hw
  have hlarge (n : ↥S) : 3 ≤ G n := by
    have := (h n).2.1
    have := Nat.pow_le_pow_left ha 5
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
  obtain ⟨U, hu, hu21⟩ := exists_subset_card_eq (by omega : 21 ≤ D.card)
  let f : Fin 21 ↪o ℕ := U.orderEmbOfFin hu21
  have hmem (i : Fin 21) : ∃ n : ↥S, C n = f i := by
    obtain ⟨n, -, he⟩ := mem_image.mp (hu (U.orderEmbOfFin_mem hu21 i))
    exact ⟨n, he⟩
  choose s hs' using hmem
  have hy (i : Fin 21) : Cover.Data (G (s i)) N (X (s i)) (f i) (q (s i)) := by
    rw [← hs']
    exact (h (s i)).2.2.1
  have hbox (i : Fin 21) : box A (f i) = t := by rw [← hs']; exact (h (s i)).2.2.2
  have hl (i : Fin 21) := large ha hn (h (s i)).2.1 (hy i)
  let pick (i : Fin 6) : Fin 21 := ⟨4*i.val,by omega⟩
  have hsel : StrictMono pick := by
    intro i j hij
    change 4*i.val < 4*j.val
    omega
  let y : Fin 6 → ℕ := f ∘ pick
  have hy' : StrictMono y := f.strictMono.comp hsel
  let pairs : Finset (Fin 6 × Fin 6) := univ.filter (fun p => p.1 < p.2)
  have hne : pairs.Nonempty := ⟨(0,1),by decide⟩
  obtain ⟨⟨i,j⟩,hij,hmin⟩ := exists_min_image pairs (fun p => y p.2 - y p.1) hne
  have hij' : i < j := (mem_filter.mp hij).2
  let L := y j - y i
  have hp : 0 < L := Nat.sub_pos_of_lt (hy' hij')
  have hsep (a b : Fin 6) (hab : a < b) : L + y a ≤ y b := by
    have hh : L ≤ y b-y a := hmin (a,b) (mem_filter.mpr ⟨mem_univ _,hab⟩)
    omega
  have herr (a : Fin 21) : (A^5)^2*(4*(X (s a))^3 - f a*N^2) ≤ 27*(X (s a))^2 :=
    remainder (h (s a)).2.1 (hy a)
  have hpos (a : Fin 21) : f a*N^2 ≤ 4*(X (s a))^3 := by
    have := (hy a).eqn
    omega
  have hgap : y 0^11 ≤ 2^15*L^30*N^2 := by
    by_contra! hbad
    let b (a : Fin 5) : Fin 21 := ⟨4*i.val+a.val,by omega⟩
    have hb : StrictMono b := by
      intro r s hrs
      change 4*i.val+r.val < 4*i.val+s.val
      omega
    have hlo : y 0 ≤ f (b 0) := f.monotone (by change 4*(0:Fin 6).val ≤ 4*i.val+(0:Fin 5).val; omega)
    have hw : f (b 4)-f (b 0) ≤ L := by
      have h1 : f (b 4) ≤ y j := f.monotone (by change 4*i.val+(4:Fin 5).val ≤ 4*j.val; omega)
      have h2 : f (b 0) = y i := rfl
      unfold L
      omega
    have hu : 2^15*(f (b 4)-f (b 0))^30*N^2 < f (b 0)^11 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)))
        (hbad.trans_le (Nat.pow_le_pow_left hlo _))
    exact i3_no_five_scaled (A := A^5) (N := N) (fun a => f (b a)) (fun a => X (s (b a)))
      (one_le_pow₀ ha) (hy 0).npos (hy (b 0)).cpos (f.strictMono.comp hb)
      (lower_four ha (hl (b 4)).1 (hl (b 4)).2) hu
      (fun a => hpos (b a)) (fun a => herr (b a))
  have he : box A (y 0) = box A (y 5) := (hbox _).trans (hbox _).symm
  exact SixNodes.Minor.no_minor (A := A^5) (N := N) (S := L) y (fun a => X (s (pick a)))
    (one_le_pow₀ ha) (hy 0).npos hp hsep (hy (pick 0)).cpos hy'
    (narrow ha he)
    (lower_five ha (hy (pick 0)).cpos (hl (pick 0)).1 (hl (pick 0)).2 hgap)
    (upper_five ha hn (hy (pick 0)).cpos (hl (pick 0)).2 he)
    (fun a => hpos (pick a)) (fun a => herr (pick a))

private theorem fixed {A N : ℕ} (ha : 1 ≤ A) (hn : N ≤ 4 * A ^ 21)
    (S : Finset ℕ) (hs : ∀ n ∈ S, At N n) : S.card ≤ 1044 * A ^ 5 := by
  classical
  let small := (range (1024 * A ^ 5)).image (fun G => G * N)
  let B := fun t => S.filter (Inside A N t)
  have hsmall : small.card ≤ 1024 * A ^ 5 := card_image_le.trans (le_of_eq (card_range _))
  have hbig : ((range (A ^ 5)).biUnion B).card ≤ A ^ 5 * 20 := by
    simpa only [card_range] using card_biUnion_le_card_mul (range (A ^ 5)) B 20 (by
      intro t _
      exact twenty ha hn (B t) (fun n h => (mem_filter.mp h).2))
  have hsub : S ⊆ small ∪ (range (A ^ 5)).biUnion B := by
    intro n hm
    obtain ⟨G, X, C, q, he, d⟩ := hs n hm
    rcases lt_or_ge G (1024 * A ^ 5) with hlt | hge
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

private theorem layer_card {A h : ℕ} (ha : 1 ≤ A) (hh : 2 ^ h ≤ A ^ 21)
    (S : Finset ℕ) (hs : ∀ n ∈ S, Layer h n) : S.card ≤ 2088 * A ^ 5 := by
  classical
  let T := S.filter (At (2 ^ h))
  let U := S.filter (At (3 * 2 ^ h))
  have ht := fixed ha (show 2 ^ h ≤ 4 * A ^ 21 by omega) T
    (fun _ h => (mem_filter.mp h).2)
  have hu := fixed ha (show 3 * 2 ^ h ≤ 4 * A ^ 21 by omega) U
    (fun _ h => (mem_filter.mp h).2)
  have hsub : S ⊆ T ∪ U := by
    intro n hn
    exact (hs n hn).elim (fun ht => mem_union_left _ (mem_filter.mpr ⟨hn, ht⟩))
      (fun hu => mem_union_right _ (mem_filter.mpr ⟨hn, hu⟩))
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

private def Low (k n : ℕ) : Prop := ∃ h < 21 * k, Layer h n

private theorem low_card (k : ℕ) (S : Finset ℕ)
    (hs : ∀ n ∈ S, Low k n) : S.card + 46000 ≤ 46000 * 2 ^ (5 * k) := by
  classical
  induction k generalizing S with
  | zero =>
    have he : S = ∅ := eq_empty_of_forall_notMem fun n hn => by
      obtain ⟨h, hh, -⟩ := hs n hn
      omega
    simp [he]
  | succ k ih =>
    let T := S.filter (Low k)
    let B := fun r : ℕ => S.filter (Layer (21 * k + r))
    have ht := ih T fun _ hn => (mem_filter.mp hn).2
    have hb : ((range 21).biUnion B).card ≤ 21 * (2088 * (2 ^ (k + 1)) ^ 5) := by
      simpa only [card_range] using card_biUnion_le_card_mul (range 21) B
        (2088 * (2 ^ (k + 1)) ^ 5) (by
          intro r hr
          have hlt := mem_range.mp hr
          have hp : 2 ^ (21 * k + r) ≤ (2 ^ (k + 1)) ^ 21 := by
            rw [← pow_mul]
            exact Nat.pow_le_pow_right (by decide) (by omega)
          apply layer_card (show 0 < 2 ^ (k + 1) by positivity) hp
          exact fun _ h => (mem_filter.mp h).2)
    have hsub : S ⊆ T ∪ (range 21).biUnion B := by
      intro n hn
      obtain ⟨h, hh, hv⟩ := hs n hn
      by_cases hl : h < 21 * k
      · exact mem_union_left _ (mem_filter.mpr ⟨hn, h, hl, hv⟩)
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨h - 21 * k, mem_range.mpr (by omega), mem_filter.mpr ⟨hn, ?_⟩⟩
      rw [Nat.add_sub_of_le (by omega : 21 * k ≤ h)]
      exact hv
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [← pow_mul, mul_comm (k + 1) 5, Nat.mul_succ, pow_add] at hb
    rw [Nat.mul_succ, pow_add]
    omega

end Fine

open Fine Finset in
/-- Two orders of divided differences give the row exponent 5/26. This counts a
row only once regardless of how many failing columns it might contain. -/
theorem Counting.cubic_count_minor (k : ℕ) (S : Finset ℕ)
    (hs : ∀ n ∈ S, n ≤ 2 ^ (26 * k) ∧ CubicBad n) :
    S.card + 46000 ≤ 46001 * 2 ^ (5 * k) := by
  classical
  let T := S.filter (Low k)
  let U := (Icc 1 (2 ^ (5 * k))).image fun v => 2 ^ (21 * k) * v
  have ht := low_card k T fun _ h => (mem_filter.mp h).2
  have hu : U.card ≤ 2 ^ (5 * k) := by
    refine card_image_le.trans ?_
    rw [Nat.card_Icc]
    omega
  have hsub : S ⊆ T ∪ U := by
    intro n hn
    obtain ⟨hl, hb⟩ := hs n hn
    obtain ⟨h, he⟩ := layer_of_bad hb
    rcases lt_or_ge h (21 * k) with hh | hh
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
    · exact Nat.pos_of_mul_pos_left (by rwa [← hv] : 0 < 2 ^ (21 * k) * v)
    · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ (21 * k))
      rw [← hv, ← pow_add, show 21 * k + 5 * k = 26 * k by omega]
      exact hl
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

end Erdos699I3
