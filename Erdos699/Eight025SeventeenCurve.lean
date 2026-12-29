module

public import Erdos699.Eight025AllMarks
public import Erdos699.Eight025FourteenPoints
public import Erdos699.Eight025AxisLimit

/-!
# A quartic containing every mark in the equality case

Interpolate only the origin and the thirteen free points. Divisibility
recovers the three other occupied points. If the coefficient of Y⁴
were zero, a four-point row would give a forbidden cubic quotient.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open ShortSpan Finset Cubic025
set_option Elab.async false
set_option maxHeartbeats 1800000

private theorem interpolate {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (he : markCount n j = 17) :
    ∃ P : Poly, (∃ X Y : ℤ, P.val X Y ≠ 0) ∧
      (∀ t : ℕ, t < 12 → ∀ s : ℕ, s < 12 → (P.val t s).natAbs ≤ 2^145) ∧
      P.val n j = 0 ∧ ∀ t : ℕ, t < 8 → ∀ s ∈ marks n j t, P.val t s = 0 := by
  let T : Finset ℕ := {3,4,6,7}
  let row := fun t => (marks n j t).image fun s => (t,s)
  let S := insert (0,0) (T.biUnion row)
  have count : S.card ≤ 14 := by
    have h := (equality_shape hij hj hbad hr he).2.1
    apply (card_insert_le ..).trans
    have hb : (T.biUnion row).card ≤ ∑ t ∈ T, (marks n j t).card :=
      card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
    have eq : (∑ t ∈ T, (marks n j t).card) = 13 := by simp [T]; omega
    rw [eq] at hb
    omega
  have mem (p : ℕ × ℕ) (hp : p ∈ S) : p.1 < 8 ∧ p.2 < 8 := by
    rcases mem_insert.mp hp with rfl|hm
    · decide
    obtain ⟨t,ht,hp'⟩ := mem_biUnion.mp hm
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hp'
    have ht' : t < 8 := by simp [T] at ht; omega
    exact ⟨ht',(mark_le hij hj hbad ht' hs).trans_lt ht'⟩
  obtain ⟨P,hn,hz,hb,hl⟩ := Box.fourteen_points count mem
  have h0 : P.val 0 0 = 0 := hz (0,0) (mem_insert_self ..)
  have hf : ∀ t ∈ T, ∀ s ∈ marks n j t, P.val t s = 0 := by
    intro t ht s hs
    apply hz (t,s)
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨t,ht,mem_image.mpr ⟨s,hs,rfl⟩⟩)
  exact ⟨P,hn,hl,P.all_marks hij hj hbad hr he (hb n j (by omega) (by omega)) h0 hf
    (fun t ht s hs => hl t (by omega) s (by omega))⟩

private theorem full_row {n j : ℕ}
    (h : (marks n j 3).card + (marks n j 4).card + (marks n j 6).card +
      (marks n j 7).card = 13) : ∃ t : ℕ, t < 8 ∧ 3 < (marks n j t).card := by
  by_contra! h3
  have := h3 3 (by decide)
  have := h3 4 (by decide)
  have := h3 6 (by decide)
  have := h3 7 (by decide)
  omega

theorem seventeen_curve {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (he : markCount n j = 17) :
    ∃ P : Poly, P.k ≠ 0 ∧
      (∀ t : ℕ, t < 12 → ∀ s : ℕ, s < 12 → (P.val t s).natAbs ≤ 2^145) ∧
      P.val n j = 0 ∧ ∀ t : ℕ, t < 8 → ∀ s ∈ marks n j t, P.val t s = 0 := by
  obtain ⟨P,hne,hl,hp,hg⟩ := interpolate hij hj hbad hr he
  refine ⟨P,?_,hl,hp,hg⟩
  intro hk
  obtain ⟨t,ht,h4⟩ := full_row (equality_shape hij hj hbad hr he).2.1
  obtain ⟨Q,hq,heq⟩ := Poly.divide_row hne hk h4 (hg t ht)
  have hb := Q.row_quotient_bound t (fun x hx y hy => by
    rw [← heq]
    exact hl x hx y (by omega))
  rw [heq] at hp
  exact no_small_cubic hij hj hbad hr Q hq hb
    ((mul_eq_zero.mp hp).resolve_left (by omega))

theorem short_axes {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (he : markCount n j = 17)
    {a : ℕ} (ha : a < 8) :
    ((range 8).filter fun t => a ∈ marks n j t).card ≤ 4 ∧
    ((range 8).filter fun t => ∃ s ∈ marks n j t, s+a=t).card ≤ 4 := by
  obtain ⟨P,hk,hl,hp,hg⟩ := seventeen_curve hij hj hbad hr he
  exact P.axis_limit hij hj hbad hr hk (fun t ht => hl t (by omega)) hp hg ha

end Erdos699.Peaks.Eight.Quartic025
