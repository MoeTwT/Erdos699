module

public import Erdos699.RowPowers
public import Erdos699.Middle
public import Erdos699.Third

/-!
# Comparing two shifted slopes in columns four and five

A row restriction supplies one small denominator at offset one or two.
A common divisor at a different offset then produces a nonzero product
with only two or three factors. The middle and third bands exclude the
possible zero factors, independently of the size of the common divisor.
-/

@[expose] public section
namespace Erdos699.Row.Shift
open Finset

set_option maxHeartbeats 950000

private theorem separated {n i j t s u r : ℕ}
    (hi : i = 4 ∨ i = 5) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hu : u = 1 ∨ u = 2) (hu' : u ≠ t) (ht : t < i)
    (hs : s ≤ t) (hr : r ≤ u) :
    (j-s)*(n-u) ≠ (j-r)*(n-t) := by
  have hm : ¬n / 2 ≤ j + 1 := fun h => hbad (near_middle (by omega) hij hj h)
  have he : ¬(n ≤ 3*j+2 ∧ 3*j ≤ n+i+1) :=
    fun h => hbad (near_third (by omega) hij hj h.1 h.2)
  intro h
  have h' : j * t + n * r + s * u = j * u + n * s + r * t := by
    zify [show s ≤ j by omega, show r ≤ j by omega, show u ≤ n by omega,
      show t ≤ n by omega] at h ⊢
    linear_combination h
  have ht4 : t ≤ 4 := by omega
  rcases hu with rfl | rfl <;> interval_cases t <;> interval_cases s <;>
    interval_cases r <;> omega

private theorem term_bound {n i j t s u r q a : ℕ}
    (hi : i = 4 ∨ i = 5) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hu : u = 1 ∨ u = 2) (hu' : u ≠ t) (ht : t < i)
    (hs : s ≤ t) (hr : r ≤ u) (hq : 0 < q) (ha : q*(j-s) = a*(n-t)) :
    0 < Nat.dist (q*(j-r)) (a*(n-u)) ∧
      Nat.dist (q*(j-r)) (a*(n-u)) ≤ q * max t u := by
  have hne : q*(j-r) ≠ a*(n-u) := by
    intro h
    apply separated hi hij hj hbad hu hu' ht hs hr
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [← Nat.mul_assoc, ← Nat.mul_assoc q, ha, h, Nat.mul_right_comm]
  have haq : a ≤ q := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n-t by omega)
    rw [← ha]
    exact Nat.mul_le_mul_left _ (by omega)
  have upper (x y z : ℕ) (hz : z ≤ x) (hx : x ≤ max t u) (hy : y ≤ max t u) :
      q*z + a*y ≤ q * max t u + a*x := by
    have h₁ := Nat.mul_le_mul_left q hz
    have h₂ := Nat.mul_le_mul_left (q-a) hx
    have h₃ := Nat.mul_le_mul_left a hy
    rw [Nat.sub_mul, Nat.sub_mul] at h₂
    have h₄ := Nat.mul_le_mul_right x haq
    have h₅ := Nat.mul_le_mul_right (max t u) haq
    omega
  have h₁ := upper t u s hs (le_max_left ..) (le_max_right ..)
  have h₂ := upper u t r hr (le_max_right ..) (le_max_left ..)
  have h₃ := Nat.mul_le_mul_left q (show s ≤ j by omega)
  have h₄ := Nat.mul_le_mul_left q (show r ≤ j by omega)
  have h₅ := Nat.mul_le_mul_left a (show t ≤ n by omega)
  have h₆ := Nat.mul_le_mul_left a (show u ≤ n by omega)
  rw [Nat.mul_sub, Nat.mul_sub] at ha hne
  rw [Nat.mul_sub, Nat.mul_sub, Nat.dist_eq_max_sub_min]
  omega

private theorem comparison_of_dvd {n i j t s u q a B : ℕ}
    (hi : i = 4 ∨ i = 5) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hu : u = 1 ∨ u = 2) (hu' : u ≠ t) (ht : t < i)
    (hs : s ≤ t) (hq : 0 < q) (ha : q*(j-s) = a*(n-t))
    (hB : 0 < B) (hd : n-u ∣ B * ∏ r ∈ range (u+1), Nat.dist (q*(j-r)) (a*(n-u))) :
    n-u ≤ B * (q * max t u) ^ (u+1) := by
  let f := fun r => Nat.dist (q*(j-r)) (a*(n-u))
  have h (r : ℕ) (hr : r ∈ range (u+1)) : 0 < f r ∧ f r ≤ q * max t u :=
    term_bound hi hij hj hbad hu hu' ht hs (Nat.le_of_lt_succ (mem_range.mp hr)) hq ha
  have hpos : 0 < ∏ r ∈ range (u+1), f r := prod_pos fun r hr => (h r hr).1
  apply (Nat.le_of_dvd (Nat.mul_pos hB hpos) hd).trans
  apply Nat.mul_le_mul_left
  simpa only [prod_const, card_range] using
    (prod_le_prod (s:=range (u+1)) (f:=f) (g:=fun _ => q * max t u)
      fun r hr => (h r hr).2)

/-- Offset `u` pays only its own small-prime factor `B`. The two slopes
need not be reduced. -/
theorem comparison {n i j t s u q a B : ℕ}
    (hi : i = 4 ∨ i = 5) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hu : u = 1 ∨ u = 2) (hu' : u ≠ t) (ht : t < i)
    (hs : s ≤ t) (hq : 0 < q) (ha : q*(j-s) = a*(n-t))
    (hB : 0 < B) (hsmall : allowed (n-u) i B) :
    n-u ≤ B * (q * max t u) ^ (u+1) :=
  comparison_of_dvd hi hij hj hbad hu hu' ht hs hq ha hB
    (support hij hj hbad (by omega : u < i) hsmall hB)

/-- A single offset works simultaneously for every denominator divisible
by three or four. At this offset the small prime loss is at most 2 or 10. -/
theorem free_offset {n i j : ℕ} (hi : i = 4 ∨ i = 5) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    ∃ u : ℕ, (u = 1 ∨ u = 2) ∧ ¬3 ∣ n-u ∧ ¬4 ∣ n-u ∧
      allowed (n-u) i (2 * extra i) := by
  have hd : 4 ∣ n ∨ 3 ∣ n := by
    rcases hi with rfl | rfl
    · have := four hij hj hbad
      omega
    · have := five hij hj hbad
      omega
  obtain ⟨u, hu, h3, h4⟩ :
      ∃ u : ℕ, (u = 1 ∨ u = 2) ∧ ¬3 ∣ n-u ∧ ¬4 ∣ n-u := by
    by_cases h : ¬3 ∣ n-1 ∧ ¬4 ∣ n-1
    · exact ⟨1, .inl rfl, h⟩
    exact ⟨2, .inr rfl, by omega⟩
  refine ⟨u, hu, h3, h4, ?_⟩
  have h := usable (x:=n-u) (e:=1) (f:=0) hi h4 h3
  have hdiv : scale i 1 0 ((n-u)%6) ∣ 2 * extra i := by
    unfold scale
    split <;> split <;> simp [Nat.mul_comm]
  exact fun p k hp hd hs => (h p k hp hd hs).trans hdiv

/-- If the offset is even, one of the first two labels already supplies
the unique factor of two. This also works for even denominators. -/
theorem free_divisor {n i j u : ℕ} (q a : ℕ)
    (hi : i = 4 ∨ i = 5) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hu : u = 1 ∨ u = 2) (h4 : ¬4 ∣ n-u) (hsmall : allowed (n-u) i (2 * extra i)) :
    n-u ∣ extra i * ∏ r ∈ range (u+1), Nat.dist (q*(j-r)) (a*(n-u)) := by
  let f := fun r => Nat.dist (q*(j-r)) (a*(n-u))
  have hd := support (a:=a) (q:=q) hij hj hbad (by omega : u < i) hsmall
    (Nat.mul_pos (by decide) (extra_pos i))
  rw [Nat.mul_assoc] at hd
  by_cases h2 : 2 ∣ n-u
  · have he : 2 ∣ ∏ r ∈ range (u+1), f r := by
      obtain ⟨r,hr,hr'⟩ : ∃ r ∈ range (u+1), 2 ∣ j-r := by
        by_cases hj' : 2 ∣ j
        · exact ⟨0,mem_range.mpr (by omega),by omega⟩
        exact ⟨1,mem_range.mpr (by omega),by omega⟩
      apply dvd_trans _ (dvd_prod_of_mem f hr)
      unfold f
      rcases le_total (q*(j-r)) (a*(n-u)) with h|h
      · rw [Nat.dist_eq_sub_of_le h]
        exact Nat.dvd_sub (h2.mul_left _) (hr'.mul_left _)
      · rw [Nat.dist_eq_sub_of_le_right h]
        exact Nat.dvd_sub (hr'.mul_left _) (h2.mul_left _)
    obtain ⟨x,hx⟩ := h2
    have hc := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ x)
    unfold f at he
    rw [hx] at he hd ⊢
    exact hc.mul_dvd_of_dvd_of_dvd (he.mul_left _)
      ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd)
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.dvd_of_dvd_mul_left hd

/-- Compare a reduced rational with the two or three labels at the free
offset. A prime factor of the denominator need not be chosen. -/
theorem rational {n i j q a : ℕ}
    (hi : i = 4 ∨ i = 5) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hcop : a.Coprime q) (hs : 3 ∣ q ∨ 4 ∣ q) (ha : 2 * a ≤ q) :
    n-2 ≤ extra i * (max q (Nat.dist (q*j) (a*n) + (q-2*a)))^3 := by
  obtain ⟨u,hu,h3,h4,hsmall⟩ := free_offset hi hij hj hbad
  have hnq : ¬q ∣ n-u := by
    intro he
    exact hs.elim (fun h => h3 (h.trans he)) (fun h => h4 (h.trans he))
  let f := fun r => Nat.dist (q*(j-r)) (a*(n-u))
  let A := max q (Nat.dist (q*j) (a*n) + (q-2*a))
  have h (r : ℕ) (_hr : r ∈ range (u+1)) : 0 < f r := by
    have hne : q*(j-r) ≠ a*(n-u) := fun he =>
      hnq (hcop.symm.dvd_of_dvd_mul_left ⟨j-r,he.symm⟩)
    unfold f
    rw [Nat.dist_eq_max_sub_min]
    omega
  have hpos : 0 < ∏ r ∈ range (u+1), f r := prod_pos h
  have hd := free_divisor q a hi hij hj hbad hu h4 hsmall
  apply (show n-2 ≤ n-u by omega).trans
  apply (Nat.le_of_dvd (Nat.mul_pos (extra_pos i) hpos) hd).trans
  apply Nat.mul_le_mul_left
  have hqj := Nat.mul_le_mul_left q (show 2 ≤ j by omega)
  have han := Nat.mul_le_mul_left a (show 2 ≤ n by omega)
  have hsum : f 0 + f u ≤ 2 * A := by
    unfold f A
    simp only [Nat.mul_sub, Nat.dist_eq_max_sub_min]
    rcases hu with rfl | rfl <;> omega
  have hpair : f 0 * f u ≤ A ^ 2 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
    rw [← Nat.mul_assoc, show 4 * A ^ 2 = (2 * A) ^ 2 by ring]
    exact (four_mul_le_sq_add _ _).trans (Nat.pow_le_pow_left hsum _)
  change (∏ r ∈ range (u+1), f r) ≤ A ^ 3
  rcases hu with rfl | rfl
  · have h0 := h 0 (mem_range.mpr (by decide))
    simp only [prod_range_succ, prod_range_zero, one_mul]
    exact hpair.trans (Nat.pow_le_pow_right (by omega) (by decide))
  · have hm : f 1 ≤ A := by
      unfold f A
      simp only [Nat.mul_sub, Nat.dist_eq_max_sub_min]
      omega
    simp only [prod_range_succ, prod_range_zero, one_mul]
    rw [Nat.mul_right_comm, pow_succ]
    exact Nat.mul_le_mul hpair hm

/-- Cubic instead of quartic growth in the distance to the third. -/
theorem third_distance {n i j : ℕ}
    (hi : i = 4 ∨ i = 5) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    n-2 ≤ extra i * (Nat.dist (3*j) n + 1)^3 := by
  have hgap : 3 ≤ Nat.dist (3*j) n := by
    rw [Nat.dist_eq_max_sub_min]
    by_contra! h
    exact hbad (near_third (by omega) hij hj (by omega) (by omega))
  have hr := rational (a:=1) (q:=3) hi hij hj hbad (by decide) (.inl dvd_rfl) (by decide)
  rw [one_mul, max_eq_right (by omega : 3 ≤ Nat.dist (3*j) n + (3-2*1))] at hr
  exact hr

/-- The denominator of the shifted ratio at any offset except 1 and 2
must grow at least as a cube root. -/
theorem shifted {n i j t s q a : ℕ}
    (hi : i = 4 ∨ i = 5) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (ht : t < i) (ht' : t = 0 ∨ 3 ≤ t)
    (hs : s ≤ t) (hq : 0 < q) (ha : q*(j-s) = a*(n-t)) :
    n-2 ≤ extra i * (q * max t 2)^3 := by
  obtain ⟨u,hu,_,h4,hsmall⟩ := free_offset hi hij hj hbad
  have hd := free_divisor q a hi hij hj hbad hu h4 hsmall
  have h := comparison_of_dvd hi hij hj hbad hu (by omega) ht hs hq ha (extra_pos i) hd
  apply (show n-2 ≤ n-u by omega).trans (h.trans _)
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left q (show max t u ≤ max t 2 by omega)) _).trans
    (Nat.pow_le_pow_right (Nat.mul_pos hq (by omega)) (by omega))

private theorem prime_slope {n i j t c p e : ℕ}
    (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ i ≤ q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j))
    (ht : t < i) (hp : p.Prime) (hip : i ≤ p) (hP : i < p^e)
    (hn : n = c * p^e + t) :
    0 < c ∧ ∃ s a : ℕ, s ≤ t ∧ c*(j-s) = a*(n-t) := by
  have he : 0 < e := by
    by_contra! h
    rw [show e = 0 by omega, pow_zero] at hP
    omega
  have hnt : n % p^e = t := by
    rw [hn, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hs : j % p^e ≤ t := by
    by_contra! h
    apply hbad ⟨p, hp, hip, Nat.dvd_gcd ?_ ?_⟩
    · apply E699B3.dvd_choose_of_digit hp (by omega) he
      rw [hnt,Nat.mod_eq_of_lt hP]
      exact ht
    · apply E699B3.dvd_choose_of_digit hp (by omega) he
      rwa [hnt]
  obtain ⟨a,ha⟩ := (Nat.dvd_sub_mod j : p^e ∣ j - j % p^e)
  refine ⟨Nat.pos_of_mul_pos_right (show 0 < c * p^e by omega), j % p^e, a, hs, ?_⟩
  rw [ha, show n-t = c * p^e by omega]
  ring

/-- A full-row criterion with an unbounded multiplier at offsets 0, 3
and (for column five) 4, with no congruence condition on the row. -/
theorem prime_power_row {n i j t c p e : ℕ}
    (hi : i = 4 ∨ i = 5) (hij : i < j) (hj : j ≤ n / 2)
    (ht : t < i) (ht' : t = 0 ∨ 3 ≤ t)
    (hp : p.Prime) (hip : i ≤ p) (hP : i < p^e) (hn : n = c * p^e + t)
    (hbig : extra i * (c * max t 2)^3 < n-2) :
    ∃ q : ℕ, q.Prime ∧ i ≤ q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain ⟨hc,s,a,hs,ha⟩ := prime_slope hij hj hbad ht hp hip hP hn
  exact hbig.not_ge (shifted hi hij hj hbad ht ht' hs hc ha)

/-- When the first offset is prime to six the product has just two factors. -/
theorem prime_power_row_square {n i j t c p e : ℕ}
    (hi : i = 4 ∨ i = 5) (hij : i < j) (hj : j ≤ n / 2)
    (ht : t < i) (ht' : t ≠ 1) (h2 : ¬2 ∣ n-1) (h3 : ¬3 ∣ n-1)
    (hp : p.Prime) (hip : i ≤ p) (hP : i < p^e) (hn : n = c * p^e + t)
    (hbig : extra i * (c * max t 1)^2 < n-1) :
    ∃ q : ℕ, q.Prime ∧ i ≤ q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain ⟨hc,s,a,hs,ha⟩ := prime_slope hij hj hbad ht hp hip hP hn
  have hsmall : allowed (n-1) i (extra i) := by
    simpa [scale] using usable (x:=n-1) (e:=0) (f:=0) hi h2 h3
  exact hbig.not_ge (comparison hi hij hj hbad (.inl rfl) (Ne.symm ht') ht hs hc ha
    (extra_pos _) hsmall)

end Erdos699.Row.Shift
