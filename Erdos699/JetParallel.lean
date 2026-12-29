module

public import Erdos699.JetLine
public import Erdos699.JetGrid

/-!
# First moments on parallel lines

On a line where assigned orders exhaust the degree, the next-to-leading
coefficient records the first moment of the assigned roots. For parallel
graphs the leading coefficient is constant, and the next coefficient
depends affinely on the intercept. This couples line tests which, taken
one at a time, only control the sum of the multiplicities.
-/

@[expose] public section
noncomputable section
namespace Erdos699.JetCover

open MvPolynomial
set_option Elab.async false

variable {K ι : Type*} [Field K]

private theorem lift_degree (k : Fin 2) (P : Polynomial K) :
    (graphLift k P).totalDegree ≤ P.natDegree := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow, map_sum]
  apply totalDegree_finsetSum_le
  intro i hi
  simp only [map_mul, map_pow]
  refine (totalDegree_mul _ _).trans ?_
  have hh : graphLift k (Polynomial.C (P.coeff i)) = C (P.coeff i) := by simp [graphLift]
  have hx : graphLift k (Polynomial.X : Polynomial K) = X k := by simp [graphLift]
  rw [hh, hx, totalDegree_C, zero_add]
  exact (totalDegree_pow _ _).trans (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi))

private theorem parallel_difference (j k : Fin 2) (hjk : j ≠ k) (a : K)
    (F : MvPolynomial (Fin 2) K) (d : ℕ) (hd : F.totalDegree ≤ d) (hd0 : 0 < d) :
    ∃ G : MvPolynomial (Fin 2) K, G.totalDegree < d ∧
      ∀ b : K, graphRestrict j a b F = graphRestrict j a 0 F +
        Polynomial.C b * graphRestrict j a b G := by
  obtain ⟨G, hG⟩ := graphLine_dvd_sub j k hjk a 0 F
  refine ⟨G, ?_, ?_⟩
  · by_cases hg : G = 0
    · simpa [hg] using hd0
    have h := (totalDegree_sub F (graphLift k (graphRestrict j a 0 F))).trans
      (max_le hd ((lift_degree _ _).trans ((graphRestrict_degree _ _ _ _).trans hd)))
    rw [hG, totalDegree_mul_of_isDomain (graphLine_ne_zero _ _ hjk _ _) hg,
      graphLine_degree _ _ hjk] at h
    omega
  · intro b
    have hcomp : (graphRestrict j a b).comp (graphLift k) = RingHom.id (Polynomial K) := by
      apply Polynomial.ringHom_ext
      · intro c
        simp [graphLift, graphRestrict]
      · simp [graphLift, graphRestrict, hjk.symm]
    have hr (P : Polynomial K) : graphRestrict j a b (graphLift k P) = P :=
      DFunLike.congr_fun hcomp P
    have hline : graphRestrict j a b (graphLine j k a 0) = Polynomial.C b := by
      simp [graphRestrict, graphLine, hjk.symm]
    have he := congrArg (graphRestrict j a b) hG
    rw [map_sub, hr, map_mul, hline] at he
    exact sub_eq_iff_eq_add'.mp he

/-- Coefficients in degrees d and d-1 along a pencil of parallel graphs. -/
theorem parallel_coefficients (j k : Fin 2) (hjk : j ≠ k) (a : K)
    (F : MvPolynomial (Fin 2) K) (d : ℕ) (hd : F.totalDegree ≤ d) (hd0 : 0 < d) :
    ∃ A B C : K, ∀ b : K, (graphRestrict j a b F).coeff d = A ∧
      (graphRestrict j a b F).coeff (d - 1) = B + b * C := by
  have top (P : MvPolynomial (Fin 2) K) (n : ℕ) (h : P.totalDegree ≤ n)
      (b : K) : (graphRestrict j a b P).coeff n = (graphRestrict j a 0 P).coeff n := by
    by_cases hn : 0 < n
    · obtain ⟨H, hH, hE⟩ := parallel_difference j k hjk a P n h hn
      rw [hE b, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt ((graphRestrict_degree j a b H).trans_lt hH),
        mul_zero, add_zero]
    · have hp := totalDegree_eq_zero_iff_eq_C.mp (show P.totalDegree = 0 by omega)
      conv_lhs => rw [hp]
      conv_rhs => rw [hp]
      simp [graphRestrict]
  obtain ⟨G, hg, he⟩ := parallel_difference j k hjk a F d hd hd0
  refine ⟨_, (graphRestrict j a 0 F).coeff (d - 1),
    (graphRestrict j a 0 G).coeff (d - 1), fun b ↦ ⟨top F d hd b, ?_⟩⟩
  rw [he b, Polynomial.coeff_add, Polynomial.coeff_C_mul, top G (d - 1) (by omega) b]

private theorem saturated_coeff (s : Finset ι) (x : ι → K) (m : ι → ℕ)
    (hx : Set.InjOn x ↑s) (Q : Polynomial K) (d : ℕ) (hd : Q.natDegree ≤ d)
    (hd0 : 0 < d) (hs : ∑ i ∈ s, m i = d)
    (hdiv : ∀ i ∈ s, (Polynomial.X - Polynomial.C (x i)) ^ m i ∣ Q) :
    Q.coeff (d - 1) = -(∑ i ∈ s, (m i : K) * x i) * Q.coeff d ∧
      (Q.coeff d = 0 → Q = 0) := by
  let f := fun i ↦ (Polynomial.X - Polynomial.C (x i)) ^ m i
  let P := ∏ i ∈ s, f i
  have hf (i : ι) (_ : i ∈ s) : (f i).Monic := (Polynomial.monic_X_sub_C _).pow _
  have hm : P.Monic := Polynomial.monic_prod_of_monic _ _ hf
  have hdeg : P.natDegree = d := by
    dsimp [P]
    rw [Polynomial.natDegree_prod_of_monic _ _ hf]
    simpa [f, Polynomial.natDegree_pow] using hs
  have hp : P ∣ Q := by
    refine Finset.prod_dvd_of_coprime ?_ hdiv
    intro i hi l hl hil
    have hne : x i ≠ x l := fun e ↦ hil (hx hi hl e)
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit).pow
  have h1 : P.coeff d = 1 := hdeg ▸ hm.coeff_natDegree
  have h2 : P.coeff (d - 1) = -(∑ i ∈ s, (m i : K) * x i) := by
    rw [← hdeg, ← Polynomial.nextCoeff_of_natDegree_pos (by omega : 0 < P.natDegree)]
    dsimp [P]
    rw [Polynomial.Monic.nextCoeff_prod _ _ hf]
    simp [f, Polynomial.Monic.nextCoeff_pow (Polynomial.monic_X_sub_C _),
      Polynomial.nextCoeff_X_sub_C, nsmul_eq_mul, Finset.sum_neg_distrib]
  obtain ⟨R, rfl⟩ := hp
  by_cases hr : R = 0
  · simp [hr]
  rw [Polynomial.natDegree_mul hm.ne_zero hr, hdeg] at hd
  have hc := Polynomial.eq_C_of_natDegree_eq_zero (show R.natDegree = 0 by omega)
  rw [hc, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, h1, h2, one_mul]
  exact ⟨rfl, fun h ↦ by rw [h, map_zero, mul_zero]⟩

/-- A common equation for the moments on every saturated line of one slope.
If its leading coefficient vanishes, every such line divides the curve. -/
theorem parallel_moments (j k : Fin 2) (hjk : j ≠ k) (a : K)
    (F : MvPolynomial (Fin 2) K) (d : ℕ) (hd : F.totalDegree ≤ d) (hd0 : 0 < d)
    (p : ι → Fin 2 → K) (hp : Function.Injective p) (m : ι → ℕ)
    (hm : ∀ i, F ∈ (RingHom.ker (eval (p i))) ^ m i) :
    ∃ A B C : K, ∀ (b : K) (s : Finset ι), (∀ i ∈ s, p i j = a * p i k + b) →
      (∑ i ∈ s, m i) = d →
      (∑ i ∈ s, (m i : K) * p i k) * A = B + b * C ∧
      (A = 0 → graphLine j k a b ∣ F) := by
  obtain ⟨u,v,w,h⟩ := parallel_coefficients j k hjk a F d hd hd0
  refine ⟨u,-v,-w,fun b s hi hs ↦ ?_⟩
  have hinj : Set.InjOn (fun i ↦ p i k) ↑s := by
    intro r hr t ht he
    apply hp
    funext l
    rcases (show l = j ∨ l = k by omega) with rfl | rfl
    · rw [hi r hr, hi t ht, show p r k = p t k from he]
    · exact he
  obtain ⟨hq, hz⟩ := saturated_coeff s (fun i ↦ p i k) m hinj (graphRestrict j a b F) d
    ((graphRestrict_degree _ _ _ _).trans hd) hd0 hs
    (fun i hsi ↦ graphRestrict_dvd j k hjk a b _ (hi i hsi) F _ (hm i))
  rw [(h b).1, (h b).2] at hq
  constructor
  · rw [mul_neg, ← neg_add, hq, neg_mul, neg_neg]
  · intro hu
    have hzero := hz ((h b).1.trans hu)
    simpa [hzero] using graphLine_dvd_sub j k hjk a b F

namespace Grid

variable {L : Type} [Field L] [CharZero L]

def fibre (c : ℕ) : Finset (Fin 36) := Finset.univ.filter (fun i ↦ x i = c)
def moment (m : Fin 36 → ℕ) (c : ℕ) : ℕ := ∑ i ∈ fibre c, m i * y i

/-- A failed arithmetic progression of first moments forces a line component
even when none of the three lines individually exceeds the degree. -/
theorem vertical_obstruction (F : Plane L) (d : ℕ) (hd : F.totalDegree ≤ d) (hd0 : 0 < d)
    (m : Fin 36 → ℕ) (hm : ∀ i, F ∈ pointIdeal (points L i) ^ m i)
    (u r : ℕ) (h0 : ∑ i ∈ fibre u, m i = d) (h1 : ∑ i ∈ fibre (u+r), m i = d)
    (h2 : ∑ i ∈ fibre (u+2*r), m i = d)
    (hne : moment m u + moment m (u+2*r) ≠ 2 * moment m (u+r)) :
    ∀ c : ℕ, (∑ i ∈ fibre c, m i) = d → graphLine 0 1 (0 : L) c ∣ F := by
  obtain ⟨A,B,C,h⟩ := parallel_moments 0 1 (by decide) 0 F d hd hd0
    (points L) (points_injective L) m hm
  have hc (c : ℕ) (hs : ∑ i ∈ fibre c, m i = d) :
      (moment m c : L) * A = B + (c : L) * C ∧ (A = 0 → graphLine 0 1 (0 : L) c ∣ F) := by
    have hi (i : Fin 36) (hi : i ∈ fibre c) : points L i 0 = 0 * points L i 1 + c := by
      rw [zero_mul, zero_add]
      exact congrArg (Nat.cast : ℕ → L) (Finset.mem_filter.mp hi).2
    simpa only [moment, Nat.cast_sum, Nat.cast_mul, show ∀ i, points L i 1 = (y i : L) from
      fun _ ↦ rfl] using h c (fibre c) hi hs
  have he : ((moment m u : L) + moment m (u+2*r) - 2 * moment m (u+r)) * A = 0 := by
    rw [sub_mul, add_mul, mul_assoc, (hc _ h0).1, (hc _ h1).1, (hc _ h2).1]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hA : A = 0 := (mul_eq_zero.mp he).resolve_left (by
    intro hx
    apply hne
    apply Nat.cast_injective (R := L)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using sub_eq_zero.mp hx)
  exact fun c hs ↦ (hc c hs).2 hA

/-- The numerical witness in JetBoundary.simultaneous_66. -/
def orders66 : Fin 36 → ℕ :=
  ![21, 11, 10, 5, 6, 5, 16, 17, 17, 16, 12, 14, 14, 14, 12,
    0, 5, 4, 4, 4, 0, 1, 9, 15, 15, 15, 9, 2, 0, 5, 11, 17, 17, 11, 5, 0]

set_option maxHeartbeats 1200000 in
theorem forced_vertical_66 (F : Plane L) (hd : F.totalDegree ≤ 66)
    (hm : ∀ i, F ∈ pointIdeal (points L i) ^ orders66 i) :
    ∀ c : Fin 4, graphLine 0 1 (0 : L) c.val ∣ F := by
  have ht : ∀ c : Fin 4, ∑ i ∈ fibre c.val, orders66 i = 66 := by decide +kernel
  have hmom : moment orders66 0 + moment orders66 (0+2*1) ≠
      2 * moment orders66 (0+1) := by decide +kernel
  exact fun c ↦ vertical_obstruction F 66 hd (by decide) orders66 hm 0 1
    (ht 0) (ht 1) (ht 2) hmom c.val (ht c)

/-- In particular this witness, which passes the separate numerical
intersection tests, cannot be realized by a single irreducible factor. -/
theorem not_irreducible_66 (F : Plane L) (hd : F.totalDegree ≤ 66)
    (hm : ∀ i, F ∈ pointIdeal (points L i) ^ orders66 i) : ¬ Irreducible F := by
  intro hi
  obtain ⟨G, hG⟩ := forced_vertical_66 F hd hm 0
  rcases hi.isUnit_or_isUnit hG with hl | hg
  · have h := hl.map (eval (fun _ ↦ (0 : L)))
    simp [graphLine] at h
  · have h := hg.map (eval (fun _ ↦ (1 : L)))
    have he : eval (fun _ ↦ (1 : L)) F = 0 := by
      obtain ⟨T, hT⟩ := forced_vertical_66 F hd hm 1
      rw [hT, map_mul]
      simp [graphLine]
    rw [hG, map_mul] at he
    simp [graphLine] at he
    exact h.ne_zero he

end Grid
end Erdos699.JetCover
