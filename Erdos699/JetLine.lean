module

public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Ring

/-!
# Removing a line from a plane curve with assigned multiplicities

Restricting to a graph produces a univariate polynomial of no larger degree.
The point-ideal conditions force powers of distinct linear factors in that
restriction.  When the prescribed sum exceeds the degree, the restriction
vanishes. A divided difference lowers the order at each incident point by
at most one, in arbitrary characteristic.
-/

@[expose] public section
noncomputable section
namespace Erdos699.JetCover

open MvPolynomial
set_option Elab.async false

variable {K ι : Type*} [Field K]

/-- The graph in either choice of coordinate direction, for `j ≠ k`. -/
def graphLine (j k : Fin 2) (a b : K) : MvPolynomial (Fin 2) K :=
  X j - (C a * X k + C b)

/-- Restrict to the graph by retaining the coordinate other than `j`. -/
def graphRestrict (j : Fin 2) (a b : K) :
    MvPolynomial (Fin 2) K →+* Polynomial K :=
  eval₂Hom Polynomial.C (fun i ↦ if i = j then
    Polynomial.C a * Polynomial.X + Polynomial.C b else Polynomial.X)

/-- Extend a univariate polynomial in the retained coordinate. -/
def graphLift (k : Fin 2) : Polynomial K →+* MvPolynomial (Fin 2) K :=
  Polynomial.eval₂RingHom C (X k)

private theorem two_coords (j k i : Fin 2) (hjk : j ≠ k) :
    i = j ∨ i = k := by omega

theorem graphLine_degree (j k : Fin 2) (hjk : j ≠ k) (a b : K) :
    (graphLine j k a b).totalDegree = 1 := by
  apply Nat.le_antisymm
  · refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
    exact (totalDegree_mul _ _).trans (by simp)
  by_contra! h
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.lt_one_iff.mp h)
  have ev (z : K) := congrArg (eval (fun i ↦ if i = j then z else 0)) he
  have h0 := ev b
  have h1 := ev (1 + b)
  simp [graphLine, hjk.symm] at h0 h1
  simp [h0] at h1

theorem graphLine_ne_zero (j k : Fin 2) (hjk : j ≠ k) (a b : K) :
    graphLine j k a b ≠ 0 := by
  intro h
  have hdeg := graphLine_degree j k hjk a b
  simp [h] at hdeg

theorem graphRestrict_degree (j : Fin 2) (a b : K) (F : MvPolynomial (Fin 2) K) :
    (graphRestrict j a b F).natDegree ≤ F.totalDegree := by
  let t := fun i ↦ if i = j then
    Polynomial.C a * Polynomial.X + Polynomial.C b else Polynomial.X
  have ht (i : Fin 2) : (t i).natDegree ≤ 1 := by
    dsimp [t]
    split
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact Polynomial.natDegree_mul_le.trans (by simp)
    · simp
  change (eval₂ Polynomial.C t F).natDegree ≤ F.totalDegree
  rw [eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro d hd
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum ?_).trans (le_totalDegree hd)
  intro i _
  exact Polynomial.natDegree_pow_le.trans
    ((Nat.mul_le_mul_left _ (ht i)).trans_eq (Nat.mul_one _))

theorem graphRestrict_eval (j k : Fin 2) (hjk : j ≠ k) (a b : K)
    (p : Fin 2 → K) (hp : p j = a * p k + b) (F : MvPolynomial (Fin 2) K) :
    (graphRestrict j a b F).eval (p k) = eval p F := by
  have e : (Polynomial.evalRingHom (p k)).comp (graphRestrict j a b) = eval p := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro c
      simp [graphRestrict]
    · intro i
      rcases two_coords j k i hjk with rfl | rfl
      · simp [graphRestrict, hp]
      · simp [graphRestrict, hjk.symm]
  exact DFunLike.congr_fun e F

/-- The restriction preserves every prescribed order at an incident point. -/
theorem graphRestrict_dvd (j k : Fin 2) (hjk : j ≠ k) (a b : K)
    (p : Fin 2 → K) (hp : p j = a * p k + b) (F : MvPolynomial (Fin 2) K)
    (m : ℕ) (hm : F ∈ (RingHom.ker (eval p)) ^ m) :
    (Polynomial.X - Polynomial.C (p k)) ^ m ∣ graphRestrict j a b F := by
  let L : Polynomial K := Polynomial.X - Polynomial.C (p k)
  have hmap : Ideal.map (graphRestrict j a b) (RingHom.ker (eval p)) ≤ Ideal.span {L} := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro G hG
    apply Ideal.mem_span_singleton.mpr
    apply Polynomial.dvd_iff_isRoot.mpr
    exact (graphRestrict_eval j k hjk a b p hp G).trans (RingHom.mem_ker.mp hG)
  have hs := Ideal.mem_map_of_mem (graphRestrict j a b) hm
  rw [Ideal.map_pow] at hs
  have hu := Ideal.pow_right_mono hmap m hs
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hu
  exact hu

/-- Subtracting the extension of the restriction always gives a multiple of
the line equation, over a field of any characteristic. -/
theorem graphLine_dvd_sub (j k : Fin 2) (hjk : j ≠ k) (a b : K)
    (F : MvPolynomial (Fin 2) K) :
    graphLine j k a b ∣ F - graphLift k (graphRestrict j a b F) := by
  let P := (graphLift k).comp (graphRestrict j a b)
  have hX (i : Fin 2) : graphLine j k a b ∣ X i - P (X i) := by
    rcases two_coords j k i hjk with rfl | rfl
    · simp [P, graphLift, graphRestrict, graphLine]
    · simp [P, graphLift, graphRestrict, hjk.symm]
  change graphLine j k a b ∣ F - P F
  induction F using MvPolynomial.induction_on with
  | C c => simp [P, graphLift, graphRestrict]
  | add u v hu hv =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hu hv
  | mul_X u i hu =>
    rw [map_mul, show u * X i - P u * P (X i) =
      (u - P u) * X i + P u * (X i - P (X i)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_right (hX i) _)

/-- A univariate polynomial with distinct prescribed roots cannot have
smaller degree than the sum of the orders, unless it is zero. -/
theorem restrict_eq_zero (s : Finset ι) (x : ι → K) (m : ι → ℕ)
    (hx : Set.InjOn x ↑s) (Q : Polynomial K)
    (hdiv : ∀ i ∈ s, (Polynomial.X - Polynomial.C (x i)) ^ m i ∣ Q)
    (hdeg : Q.natDegree < ∑ i ∈ s, m i) : Q = 0 := by
  let f := fun i ↦ (Polynomial.X - Polynomial.C (x i)) ^ m i
  have hprod : (∏ i ∈ s, f i) ∣ Q := by
    refine Finset.prod_dvd_of_coprime ?_ hdiv
    intro i hi l hl hil
    have hne : x i ≠ x l := fun e ↦ hil (hx hi hl e)
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit).pow
  have hmonic (i : ι) : (f i).Monic := (Polynomial.monic_X_sub_C _).pow _
  have he : (∏ i ∈ s, f i).natDegree = ∑ i ∈ s, m i := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ ↦ hmonic i)]
    simp [f, Polynomial.natDegree_pow]
  by_contra hn
  exact hdeg.not_ge (he.symm.trans_le (Polynomial.natDegree_le_of_dvd hprod hn))

/-- Bézout's inequality for one line, with arbitrary multiplicity data. The
set `s` may contain just a selection of the points lying on the line. -/
theorem graphLine_dvd (j k : Fin 2) (hjk : j ≠ k) (a b : K)
    (s : Finset ι) (p : ι → Fin 2 → K) (m : ι → ℕ)
    (hpt : Set.InjOn p ↑s) (hinc : ∀ i ∈ s, p i j = a * p i k + b)
    (F : MvPolynomial (Fin 2) K)
    (hjet : ∀ i ∈ s, F ∈ (RingHom.ker (eval (p i))) ^ m i)
    (hweight : F.totalDegree < ∑ i ∈ s, m i) :
    graphLine j k a b ∣ F := by
  have hinj : Set.InjOn (fun i ↦ p i k) ↑s := by
    intro i hi l hl he
    apply hpt hi hl
    funext r
    rcases two_coords j k r hjk with rfl | rfl
    · rw [hinc i hi, hinc l hl, show p i k = p l k from he]
    · exact he
  have hz : graphRestrict j a b F = 0 := by
    refine restrict_eq_zero s (fun i ↦ p i k) m hinj _ ?_
      ((graphRestrict_degree j a b F).trans_lt hweight)
    exact fun i hi ↦ graphRestrict_dvd j k hjk a b (p i) (hinc i hi) F (m i) (hjet i hi)
  simpa [hz] using graphLine_dvd_sub j k hjk a b F

/-- A divided difference along a retraction reduces ideal-adic order by at
most one. This argument uses products in the ideal, without derivatives. -/
theorem divided_difference_mem {A : Type*} [CommRing A]
    (I : Ideal A) (L : A) (hL : L ∈ I) (P : A →+* A)
    (hdiv : ∀ u, L ∣ u - P u) (n : ℕ) (F : A) (hF : F ∈ I ^ n) :
    ∃ G, F - P F = L * G ∧ G ∈ I ^ (n - 1) := by
  induction n generalizing F with
  | zero =>
    obtain ⟨G, hG⟩ := hdiv F
    exact ⟨G, hG, by simp [Ideal.one_eq_top]⟩
  | succ n ih =>
    rw [pow_succ] at hF
    rw [Nat.succ_sub_one]
    refine Submodule.mul_induction_on hF ?_ ?_
    · intro u hu v hv
      obtain ⟨r, hr, hrI⟩ := ih u hu
      obtain ⟨t, ht⟩ := hdiv v
      have hvI : P v ∈ I := by
        have h := I.sub_mem hv (I.mul_mem_right t hL)
        rwa [← ht, sub_sub_cancel] at h
      refine ⟨u * t + r * P v, ?_, add_mem ((I ^ n).mul_mem_right t hu) ?_⟩
      · rw [map_mul]
        calc
          u * v - P u * P v = u * (v - P v) + (u - P u) * P v := by ring
          _ = L * (u * t + r * P v) := by rw [hr, ht]; ring
      · apply Ideal.pow_le_pow_right (I := I) (show n ≤ n - 1 + 1 by omega)
        rw [pow_succ]
        exact Ideal.mul_mem_mul hrI hvI
    · rintro u v ⟨r, hr, hrI⟩ ⟨t, ht, htI⟩
      exact ⟨r + t, by rw [map_add, add_sub_add_comm, hr, ht, mul_add], add_mem hrI htI⟩

/-- At an incident point removal costs at most one vanishing order. -/
theorem graphLine_cancel_on (j k : Fin 2) (hjk : j ≠ k) (a b : K)
    (p : Fin 2 → K) (hp : p j = a * p k + b)
    (G : MvPolynomial (Fin 2) K) (n : ℕ)
    (h : graphLine j k a b * G ∈ (RingHom.ker (eval p)) ^ n) :
    G ∈ (RingHom.ker (eval p)) ^ (n - 1) := by
  have hL : graphLine j k a b ∈ RingHom.ker (eval p) := by
    simp [RingHom.mem_ker, graphLine, hp]
  let P := (graphLift k).comp (graphRestrict j a b)
  have hPL : P (graphLine j k a b) = 0 := by
    simp [P, graphLine, graphRestrict, hjk.symm]
  obtain ⟨H, he, hH⟩ := divided_difference_mem _ _ hL P
    (graphLine_dvd_sub j k hjk a b) n _ h
  rw [map_mul, hPL, zero_mul, sub_zero] at he
  rwa [mul_left_cancel₀ (graphLine_ne_zero j k hjk a b) he]

/-- A factor that does not vanish at the point can be cancelled without
losing any order. -/
theorem cancel_off {σ : Type*} (p : σ → K) (L G : MvPolynomial σ K)
    (hL : eval p L ≠ 0) (n : ℕ)
    (h : L * G ∈ (RingHom.ker (eval p)) ^ n) :
    G ∈ (RingHom.ker (eval p)) ^ n := by
  let I := RingHom.ker (eval p)
  change G ∈ I ^ n
  change L * G ∈ I ^ n at h
  induction n with
  | zero => simp [Ideal.one_eq_top]
  | succ n ih =>
    have hG := ih (Ideal.pow_le_pow_right (Nat.le_succ n) h)
    have hdiff : C (eval p L) - L ∈ I := by simp [I, RingHom.mem_ker]
    have hm : (C (eval p L) - L) * G ∈ I ^ (n + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul hdiff hG
    have hc := add_mem hm h
    rw [sub_mul, sub_add_cancel] at hc
    have hinv := (I ^ (n + 1)).mul_mem_left (C (eval p L)⁻¹) hc
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hL, map_one, one_mul] at hinv

/-- Remove one forced line and retain all residual point-ideal conditions. -/
theorem remove_line [DecidableEq ι] (j k : Fin 2) (hjk : j ≠ k) (a b : K)
    (s : Finset ι) (p : ι → Fin 2 → K) (m : ι → ℕ)
    (hpt : Set.InjOn p ↑s) (hinc : ∀ i, i ∈ s ↔ p i j = a * p i k + b)
    (F : MvPolynomial (Fin 2) K) (hF : F ≠ 0)
    (hjet : ∀ i, F ∈ (RingHom.ker (eval (p i))) ^ m i)
    (hweight : F.totalDegree < ∑ i ∈ s, m i) :
    ∃ G, F = graphLine j k a b * G ∧ G ≠ 0 ∧ F.totalDegree = G.totalDegree + 1 ∧
      ∀ i, G ∈ (RingHom.ker (eval (p i))) ^ (m i - if i ∈ s then 1 else 0) := by
  obtain ⟨G, hFG⟩ := graphLine_dvd j k hjk a b s p m hpt
    (fun i ↦ (hinc i).mp) F (fun i _ ↦ hjet i) hweight
  have hG : G ≠ 0 := fun e ↦ hF (by rw [hFG, e, mul_zero])
  refine ⟨G, hFG, hG, ?_, fun i ↦ ?_⟩
  · rw [hFG, totalDegree_mul_of_isDomain (graphLine_ne_zero j k hjk a b) hG,
      graphLine_degree j k hjk, Nat.add_comm]
  · have hi := hjet i
    rw [hFG] at hi
    by_cases hs : i ∈ s
    · rw [ite_eq_left hs]
      exact graphLine_cancel_on j k hjk a b (p i) ((hinc i).mp hs) G (m i) hi
    · rw [ite_eq_right hs, Nat.sub_zero]
      refine cancel_off (p i) (graphLine j k a b) G ?_ (m i) hi
      simpa [graphLine, sub_eq_zero] using mt (hinc i).mpr hs

end Erdos699.JetCover
