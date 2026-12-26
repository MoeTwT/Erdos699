module

public import Erdos699.SlotPeak

/-!
# Bounding weighted sums of six peaks, including collisions

Let g be the number of occupied positions and r = min(3,6-g).
For g ≥ 3, at most r positions can contain multiple peaks. The first
k positions have total level at most the sum of the largest
min(k,g)-r individual caps plus r full positions if k ≥ r. Smaller
prefixes only need k full positions. When g ≤ 3, three full positions
suffice. The sum of all six individual caps gives a second upper bound
on each prefix. Summation by parts combines the prefix bounds.
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen
open Finset Slots

set_option exponentiation.threshold 1000000

private abbrev value (n p : ℕ) := Nat.clog n ((top n 14 p)^1000000)

def prefixBound (L : List ℕ) (r k : ℕ) : ℕ :=
  min L.sum (min r k * 1000006 + (L.take (min k (6-r) - r)).sum)

def caseBound (m : ℕ → ℕ) (L : List ℕ) (r : ℕ) : ℕ :=
  (m 0 - m 1) * prefixBound L r 1 +
  (m 1 - m 2) * prefixBound L r 2 +
  (m 2 - m 3) * prefixBound L r 3 +
  (m 3 - m 4) * prefixBound L r 4 +
  (m 4 - m 5) * prefixBound L r 5 +
  m 5 * prefixBound L r 6

/-- The checker needs a kernel-reducible comparison in downstream modules. -/
def putCap (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≥ y then x :: y :: ys else y :: putCap x ys

def sortCaps : List ℕ → List ℕ
  | [] => []
  | x :: xs => putCap x (sortCaps xs)

private theorem putCap_eq (x : ℕ) (A : List ℕ) :
    putCap x A = A.orderedInsert (· ≥ ·) x := by
  induction A with
  | nil => simp [putCap]
  | cons y ys ih => simp only [putCap, List.orderedInsert_cons, ih]

theorem sortCaps_eq (A : List ℕ) : sortCaps A = A.insertionSort (· ≥ ·) := by
  induction A with
  | nil => simp [sortCaps]
  | cons x xs ih => simp only [sortCaps, putCap_eq, List.insertionSort_cons, ih]

def box (m : ℕ → ℕ) (A : List ℕ) : ℕ :=
  let L := sortCaps A
  max (max (caseBound m L 0) (caseBound m L 1)) (max (caseBound m L 2) (caseBound m L 3))

private theorem recover {n p : ℕ} (hn : 1 < n) (hp : p.Prime) :
    n ^ value n p ≤ n * top n 14 p ^ 1000000 := by
  by_cases h : value n p = 0
  · have ht : 0 < top n 14 p := pow_pos hp.pos _
    rw [h, pow_zero]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have he : n^(value n p-1) < top n 14 p ^ 1000000 :=
    Nat.pow_lt_of_lt_clog (Nat.sub_lt (Nat.pos_of_ne_zero h) (by decide))
  calc
    _ = n * n^(value n p-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    _ ≤ _ := Nat.mul_le_mul_left _ he.le

private theorem top_prod {n x : ℕ} {s : Finset ℕ} (hp : s ⊆ indices 14)
    (hd : ∀ p ∈ s, top n 14 p ∣ x) : ∏ p ∈ s, top n 14 p ∣ x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s he ih =>
    rw [prod_insert he]
    have hs : s ⊆ indices 14 := (subset_insert p s).trans hp
    have hpr := (mem_filter.mp (hp (mem_insert_self p s))).2
    have hco : (top n 14 p).Coprime (∏ q ∈ s, top n 14 q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact ((Nat.coprime_primes hpr (mem_filter.mp (hs hq)).2).mpr
        (by rintro rfl; contradiction)).pow _ _
    exact hco.mul_dvd_of_dvd_of_dvd (hd _ (mem_insert_self ..))
      (ih hs (fun q hq => hd q (mem_insert_of_mem hq)))

private theorem collision {n : ℕ} {pos : ℕ → ℕ} (hn : 14 ≤ n)
    (hd : ∀ p, top n 14 p ∣ n-pos p) {t : ℕ} (ht : t < 14) :
    ∑ p ∈ indices 14 with pos p = t, value n p ≤ 1000006 := by
  let s := (indices 14).filter fun p => pos p = t
  have hs : s ⊆ indices 14 := filter_subset _ _
  have hcnt : s.card ≤ 6 := (card_le_card hs).trans (by decide +kernel)
  have hx : ∏ p ∈ s, top n 14 p ≤ n := by
    apply le_trans _ (Nat.sub_le n t)
    apply Nat.le_of_dvd (by omega)
    apply top_prod hs
    intro p hp
    rw [← (mem_filter.mp hp).2]
    exact hd p
  have hn' : 1 < n := by omega
  apply (Nat.pow_le_pow_iff_right hn').mp
  change n^(∑ p ∈ s, value n p) ≤ _
  calc
    _ = ∏ p ∈ s, n^(value n p) := (prod_pow_eq_pow_sum ..).symm
    _ ≤ ∏ p ∈ s, (n * top n 14 p ^ 1000000) :=
      prod_le_prod (fun p hp => recover hn' (mem_filter.mp (hs hp)).2)
    _ = n^s.card * (∏ p ∈ s, top n 14 p)^1000000 := by
      rw [prod_mul_distrib, prod_const, prod_pow]
    _ ≤ n^6 * n^1000000 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hcnt) (Nat.pow_le_pow_left hx _)
    _ = _ := by rw [← pow_add]

private theorem threshold {L : List ℕ} (h : L.Pairwise (· ≥ ·)) (k : ℕ) :
    ∃ θ : ℕ, (∀ B : ℕ, (∀ x ∈ L, x ≤ B) → θ ≤ B) ∧
      k*θ + (L.map (· - θ)).sum = (L.take k).sum := by
  induction L generalizing k with
  | nil => exact ⟨0, fun _ _ => Nat.zero_le _, by simp⟩
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp h
    cases k with
    | zero =>
      refine ⟨x,fun _ hh => hh x (List.mem_cons_self ..),?_⟩
      have hz : (xs.map (· - x)).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
        exact Nat.sub_eq_zero_of_le (hx z hz)
      simp [hz]
    | succ k =>
      obtain ⟨θ,hb,he⟩ := ih hs k
      have ht : θ ≤ x := hb x hx
      refine ⟨θ,fun B hB => ht.trans (hB x (List.mem_cons_self ..)),?_⟩
      simp only [List.map_cons, List.sum_cons, List.take_succ_cons, Nat.succ_mul]
      omega


private def first (pos a : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ p ∈ indices 14, if pos p < k then a p else 0

private theorem price {s : Finset ℕ} {a U : ℕ → ℕ} {θ : ℕ} (hθ : θ ≤ 1000006)
    (hs : s.Nonempty) (ha : ∑ p ∈ s, a p ≤ 1000006)
    (hU : ∀ p ∈ s, a p ≤ U p) :
    (∑ p ∈ s, a p) + (1000006 - θ) ≤ θ + ∑ p ∈ s, ((U p - θ) + (1000006 - θ)) := by
  rcases eq_or_lt_of_le (show 1 ≤ s.card from card_pos.mpr hs) with he | he
  · obtain ⟨p,hp⟩ := card_eq_one.mp he.symm
    subst s
    have := hU p (mem_singleton_self _)
    rw [sum_singleton, sum_singleton]
    omega
  rw [sum_add_distrib, sum_const, smul_eq_mul]
  have h := Nat.mul_le_mul_right (1000006-θ) (show 2 ≤ s.card from he)
  omega

private theorem first_bounds {pos a U : ℕ → ℕ} {θ : ℕ} (hθ : θ ≤ 1000006)
    (hU : ∀ p ∈ indices 14, a p ≤ U p)
    (hc : ∀ t ∈ (indices 14).image pos, ∑ p ∈ indices 14 with pos p = t, a p ≤ 1000006)
    (k : ℕ) :
    let g := ((indices 14).image pos).card
    first pos a k ≤ min k g * 1000006 ∧
    first pos a k + g*(1000006-θ) ≤
      min k g * θ + ((∑ p ∈ indices 14, (U p - θ)) + 6*(1000006-θ)) := by
  let T := (indices 14).image pos
  let d := 1000006-θ
  let w := fun p => if pos p < k then a p else 0
  let v := fun p => (U p - θ) + d
  have hm : ∀ p ∈ indices 14, pos p ∈ T := fun _ hp => mem_image_of_mem _ hp
  have hsub : T.filter (· < k) ⊆ range k := fun t ht => mem_range.mpr (mem_filter.mp ht).2
  have count (x : ℕ) : (∑ t ∈ T, if t < k then x else 0) ≤ min k T.card * x := by
    rw [← sum_filter, sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (le_min ((card_le_card hsub).trans_eq (card_range k))
      (card_le_card (filter_subset _ _)))
  have each (t : ℕ) (ht : t ∈ T) :
      (∑ p ∈ indices 14 with pos p = t, w p) ≤ (if t < k then 1000006 else 0) ∧
      (∑ p ∈ indices 14 with pos p = t, w p) + d ≤
        (if t < k then θ else 0) + ∑ p ∈ indices 14 with pos p = t, v p := by
    obtain ⟨p,hp,hpt⟩ := mem_image.mp ht
    have hmem : p ∈ (indices 14).filter (fun q => pos q = t) := mem_filter.mpr ⟨hp,hpt⟩
    have e : (∑ q ∈ indices 14 with pos q = t, w q) =
        ∑ q ∈ indices 14 with pos q = t, if t < k then a q else 0 := by
      apply sum_congr rfl
      intro q hq
      unfold w
      rw [(mem_filter.mp hq).2]
    rw [e]
    by_cases h : t < k
    · simp only [ite_eq_left h]
      have ht' := hc t (hpt ▸ hm p hp)
      exact ⟨ht',price hθ ⟨p,hmem⟩ ht' (fun q hq => hU q (mem_filter.mp hq).1)⟩
    · simp only [ite_eq_right h, sum_const_zero, zero_add]
      refine ⟨le_rfl, le_trans (show d ≤ v p from Nat.le_add_left _ _) ?_⟩
      exact single_le_sum (f:=v) (fun _ _ => Nat.zero_le _) hmem
  have h1 := sum_le_sum (s:=T) (fun t ht => (each t ht).1)
  have h2 := sum_le_sum (s:=T) (fun t ht => (each t ht).2)
  rw [sum_fiberwise_of_maps_to hm w] at h1
  rw [sum_add_distrib, sum_fiberwise_of_maps_to hm w, sum_const, smul_eq_mul,
    sum_add_distrib, sum_fiberwise_of_maps_to hm v] at h2
  have hv : (∑ p ∈ indices 14, v p) = (∑ p ∈ indices 14, (U p - θ)) + 6*d := by
    unfold v
    rw [sum_add_distrib, sum_const, smul_eq_mul, show (indices 14).card = 6 by decide +kernel]
  rw [hv] at h2
  exact ⟨h1.trans (count _), h2.trans (Nat.add_le_add_right (count _) _)⟩

private theorem six_sum (U f : ℕ → ℕ) :
    ∑ p ∈ indices 14, f (U p) = ([U 2,U 3,U 5,U 7,U 11,U 13].map f).sum := by
  have hi : indices 14 = ([2,3,5,7,11,13] : List ℕ).toFinset := by decide +kernel
  rw [hi, List.sum_toFinset _ (by decide)]
  rfl

private theorem allocation {z g r s θ extra : ℕ} (hθ : θ ≤ 1000006)
    (he : r + g = 6)
    (hx : z + g*(1000006-θ) ≤ (r+s)*θ + (extra + 6*(1000006-θ))) :
    z ≤ r*1000006 + (s*θ + extra) := by
  have hz : r*θ + r*(1000006-θ) = r*1000006 := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hθ]
  rw [← he, Nat.add_mul, Nat.add_mul] at hx
  omega

private theorem prefix_le {pos a U : ℕ → ℕ}
    (hU : ∀ p ∈ indices 14, a p ≤ U p)
    (hc : ∀ t ∈ (indices 14).image pos, ∑ p ∈ indices 14 with pos p = t, a p ≤ 1000006)
    (k : ℕ) :
    let g := ((indices 14).image pos).card
    let L := [U 2,U 3,U 5,U 7,U 11,U 13].insertionSort (· ≥ ·)
    first pos a k ≤ prefixBound L (min 3 (6-g)) k := by
  let g := ((indices 14).image pos).card
  let r := min 3 (6-g)
  let L := [U 2,U 3,U 5,U 7,U 11,U 13].insertionSort (· ≥ ·)
  have hl : g ≤ 6 := card_image_le.trans (by decide +kernel : (indices 14).card ≤ 6)
  have hp : L.Perm [U 2,U 3,U 5,U 7,U 11,U 13] := List.perm_insertionSort ..
  apply le_min
  · have hs : first pos a k ≤ ∑ p ∈ indices 14, id (U p) := by
      apply sum_le_sum
      intro p hp
      split
      · exact hU p hp
      · exact Nat.zero_le _
    rw [six_sum U id, List.map_id] at hs
    exact hs.trans_eq hp.sum_eq.symm
  have hcap : first pos a k ≤ min k g * 1000006 :=
    (first_bounds (θ:=0) (by decide) hU hc k).1
  by_cases h : g ≤ 3 ∨ k ≤ r
  · exact hcap.trans ((Nat.mul_le_mul_right _ (show min k g ≤ min r k by unfold r at *; omega)).trans
      (Nat.le_add_right _ _))
  let s := min k (6-r) - r
  have he : r + g = 6 := by unfold r at *; omega
  have hk : min r k = r := by omega
  have hs : r + s = min k g := by unfold s; omega
  change first pos a k ≤ min r k * 1000006 + (L.take s).sum
  rw [hk]
  obtain ⟨θ,_,hθ⟩ := threshold (show L.Pairwise (· ≥ ·) from List.pairwise_insertionSort ..) s
  rw [← hθ]
  by_cases hθ' : θ ≤ 1000006
  · have hx : first pos a k + g*(1000006-θ) ≤
        min k g * θ + ((∑ p ∈ indices 14, (U p - θ)) + 6*(1000006-θ)) :=
      (first_bounds hθ' hU hc k).2
    have ht : (∑ p ∈ indices 14, (U p - θ)) = (L.map (· - θ)).sum :=
      (six_sum U (· - θ)).trans (hp.map _).sum_eq.symm
    rw [ht, ← hs] at hx
    exact allocation hθ' he hx
  · rw [← hs, add_mul] at hcap
    have hw := Nat.mul_le_mul_left s (le_of_not_ge hθ')
    exact hcap.trans (Nat.add_le_add_left (hw.trans (Nat.le_add_right ..)) _)

private theorem telescope {m : ℕ → ℕ} (hm : ∀ s < 13, m (s+1) ≤ m s) {t : ℕ} (ht : t < 14) :
    m t ≤ (m 0 - m 1) * (if t < 1 then 1 else 0) +
      (m 1 - m 2) * (if t < 2 then 1 else 0) +
      (m 2 - m 3) * (if t < 3 then 1 else 0) +
      (m 3 - m 4) * (if t < 4 then 1 else 0) +
      (m 4 - m 5) * (if t < 5 then 1 else 0) +
      m 5 * (if t < 14 then 1 else 0) := by
  have h0 : m 1 ≤ m 0 := hm 0 (by decide)
  have h1 : m 2 ≤ m 1 := hm 1 (by decide)
  have h2 : m 3 ≤ m 2 := hm 2 (by decide)
  have h3 : m 4 ≤ m 3 := hm 3 (by decide)
  have h4 : m 5 ≤ m 4 := hm 4 (by decide)
  by_cases h : t < 5
  · interval_cases t <;> simp <;> omega
  have h5 : m t ≤ m 5 := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases h' : t < 5
      · rw [show t+1 = 5 by omega]
      exact (hm t (by omega)).trans (ih (by omega) h')
  rw [ite_eq_left ht, mul_one]
  exact h5.trans (Nat.le_add_left ..)

private theorem weighted_prefix {pos a m : ℕ → ℕ} (ht : ∀ p, pos p < 14)
    (hm : ∀ s < 13, m (s+1) ≤ m s) :
    ∑ p ∈ indices 14, m (pos p) * a p ≤
      (m 0 - m 1) * first pos a 1 + (m 1 - m 2) * first pos a 2 +
      (m 2 - m 3) * first pos a 3 + (m 3 - m 4) * first pos a 4 +
      (m 4 - m 5) * first pos a 5 + m 5 * first pos a 14 := by
  simp only [first, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_le_sum
  intro p _
  have h := Nat.mul_le_mul_right (a p) (telescope hm (ht p))
  simpa only [add_mul, mul_assoc, ite_mul, one_mul, zero_mul] using h

theorem box_sound {n : ℕ} {pos m U : ℕ → ℕ} (hn : 14 ≤ n)
    (ht : ∀ p, pos p < 14) (hd : ∀ p, top n 14 p ∣ n-pos p)
    (hm : ∀ s < 13, m (s+1) ≤ m s)
    (hU : ∀ p ∈ indices 14, Nat.clog n ((top n 14 p)^1000000) ≤ U p) :
    (∑ p ∈ indices 14, m (pos p) * Nat.clog n ((top n 14 p)^1000000)) ≤
      box m [U 2,U 3,U 5,U 7,U 11,U 13] := by
  let r := min 3 (6-((indices 14).image pos).card)
  let L := [U 2,U 3,U 5,U 7,U 11,U 13].insertionSort (· ≥ ·)
  have hr : r ≤ 3 := min_le_left _ _
  have hc (t : ℕ) (h : t ∈ (indices 14).image pos) :
      ∑ p ∈ indices 14 with pos p = t, value n p ≤ 1000006 := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact collision hn hd (ht p)
  have hf (k : ℕ) : first pos (value n) k ≤ prefixBound L r k := prefix_le hU hc k
  have h6 : first pos (value n) 14 ≤ prefixBound L r 6 := by
    have h := hf 14
    unfold prefixBound at h ⊢
    rw [show min r 14 = min r 6 by omega, show min 14 (6-r) = min 6 (6-r) by omega] at h
    exact h
  apply (weighted_prefix (a:=value n) ht hm).trans
  apply le_trans (b:=caseBound m L r)
  · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left _ (hf 1)) (Nat.mul_le_mul_left _ (hf 2)))
      (Nat.mul_le_mul_left _ (hf 3))) (Nat.mul_le_mul_left _ (hf 4)))
      (Nat.mul_le_mul_left _ (hf 5))) (Nat.mul_le_mul_left _ h6)
  unfold box
  rw [sortCaps_eq]
  change caseBound m L r ≤ max (max (caseBound m L 0) (caseBound m L 1))
      (max (caseBound m L 2) (caseBound m L 3))
  interval_cases r <;> omega

end Erdos699.Peaks.Fourteen
