module

public import Erdos699.EightJetLineReduction

/-!
# Interpolation from a line schedule

The input is a list of lines exhausting the assigned multiplicities.
For each exceptional power along the schedule provide an equivalent
polynomial of degree at most d. This proves surjectivity of all jets.
-/

@[expose] public section
noncomputable section
namespace Erdos699.JetCover.LineReduction
open MvPolynomial Finset
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {K ι : Type} [Field K]
variable (p : ι → Fin 2 → K) (m : ι → ℕ) (d : ℕ)

/-- The polynomials agreeing locally with some polynomial of degree at most d. -/
def represented : Submodule K (Plane K) where
  carrier := {F | ∃ G ∈ space K (d+1), ∀ i, F - G ∈ pointIdeal (p i) ^ m i}
  zero_mem' := ⟨0, zero_mem _, fun i => by simp⟩
  add_mem' := by
    rintro F G ⟨A,hA,ha⟩ ⟨B,hB,hb⟩
    refine ⟨A+B, add_mem hA hB, fun i => ?_⟩
    rw [add_sub_add_comm]
    exact add_mem (ha i) (hb i)
  smul_mem' := by
    rintro c F ⟨A,hA,ha⟩
    refine ⟨c • A, (space K _).smul_mem _ hA, fun i => ?_⟩
    rw [← smul_sub, smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ (ha i)

theorem represented_of_degree {F : Plane K} (h : F.totalDegree ≤ d) :
    F ∈ represented p m d :=
  ⟨F, mem_space.mpr (Or.inr (Nat.lt_succ_of_le h)), fun i => by simp⟩

private theorem represented_of_zero {F : Plane K} (h : ∀ i, F ∈ pointIdeal (p i) ^ m i) :
    F ∈ represented p m d :=
  ⟨0, zero_mem _, fun i => by simpa using h i⟩

variable [DecidableEq K] [Fintype ι]

/-- Only the pairs with i + q greater than d require a certificate. -/
def Covers : List (Line K) → (ι → ℕ) → Plane K → ℕ → Prop
  | [], b, _, _ => ∀ i, b i = 0
  | l :: ls, b, T, i =>
      (∀ q < l.mass p b, d < i+q → T * X l.k ^ q ∈ represented p m d) ∧
      Covers ls (l.rest p b) (T * l.eqn) (i+1)

private theorem prefix_mem (l : Line K) (b : ι → ℕ)
    (T : Plane K) (i : ℕ) (ht : T.totalDegree ≤ i)
    (hh : ∀ q < l.mass p b, d < i+q → T * X l.k ^ q ∈ represented p m d)
    (Q : Polynomial K) (hq : Q = 0 ∨ Q.natDegree < l.mass p b) :
    T * graphLift l.k Q ∈ represented p m d := by
  rcases hq with rfl | hq
  · simp
  rw [Q.as_sum_range_C_mul_X_pow, map_sum, mul_sum]
  apply Submodule.sum_mem
  intro q hq'
  have hu := (Nat.le_of_lt_succ (mem_range.mp hq')).trans_lt hq
  have ha : T * X l.k ^ q ∈ represented p m d := by
    by_cases h : d < i + q
    · exact hh q hu h
    apply represented_of_degree
    exact (totalDegree_mul _ _).trans (add_le_add ht
      ((totalDegree_pow _ _).trans (by simp)) |>.trans (Nat.le_of_not_gt h))
  have he := (represented p m d).smul_mem (Q.coeff q) ha
  rw [smul_eq_C_mul, mul_left_comm] at he
  have hc : graphLift l.k (Polynomial.C (Q.coeff q)) = C (Q.coeff q) := by simp [graphLift]
  have hx : graphLift l.k (Polynomial.X : Polynomial K) = X l.k := by simp [graphLift]
  simpa only [map_mul, map_pow, hc, hx] using he

private theorem covers_all (ls : List (Line K)) (b : ι → ℕ)
    (T : Plane K) (i : ℕ) (ht : T.totalDegree ≤ i)
    (hp : ∀ x, ∀ G ∈ pointIdeal (p x) ^ b x, T*G ∈ pointIdeal (p x) ^ m x)
    (h : Covers p m d ls b T i) (F : Plane K) :
    T * F ∈ represented p m d := by
  induction ls generalizing b T i F with
  | nil =>
    apply represented_of_zero
    intro x
    apply hp
    have hb : b x = 0 := h x
    simp [hb, Ideal.one_eq_top]
  | cons l ls ih =>
    rw [Covers] at h
    have ht' : (T*l.eqn).totalDegree ≤ i+1 := by
      apply (totalDegree_mul _ _).trans
      exact add_le_add ht (graphLine_degree _ _ l.ne _ _).le
    have hp' (x) (G : Plane K) (hg : G ∈ pointIdeal (p x) ^ l.rest p b x) :
        T*l.eqn*G ∈ pointIdeal (p x) ^ m x := by
      rw [mul_assoc]
      apply hp
      by_cases hx : l.hit (p x)
      · have hl : l.eqn ∈ pointIdeal (p x) := by
          apply RingHom.mem_ker.mpr
          simp [Line.eqn, graphLine, show p x l.j = _ from hx]
        rw [Line.rest, ite_eq_left hx] at hg
        have hm := Ideal.mul_mem_mul hl hg
        rw [← pow_succ'] at hm
        exact Ideal.pow_le_pow_right (by omega : b x ≤ b x - 1 + 1) hm
      · rw [Line.rest, ite_eq_right hx] at hg
        exact Ideal.mul_mem_left _ _ hg
    obtain ⟨Q,hq,G,E,he,hf⟩ := l.divide p b F
    rw [hf, mul_add, mul_add, ← mul_assoc T l.eqn]
    exact add_mem (add_mem (prefix_mem p m d l b T i ht h.1 Q hq)
      (ih _ _ _ ht' hp' h.2 G)) (represented_of_zero p m d fun x => hp x E (he x))

omit [DecidableEq K] in
private theorem apart {x y : Fin 2 → K} (h : x ≠ y) :
    IsCoprime (pointIdeal x) (pointIdeal y) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let f : Plane K := (X i - C (x i)) * C (y i - x i)⁻¹
  have hf : eval x f = 0 := by simp [f]
  have hg : eval y f = 1 := by
    simp only [f,map_mul,map_sub,eval_X,eval_C]
    exact mul_inv_cancel₀ (sub_ne_zero.mpr hi.symm)
  exact Ideal.isCoprime_iff_exists.mpr ⟨f,RingHom.mem_ker.mpr hf,1-f,
    RingHom.mem_ker.mpr (by rw [map_sub,map_one,hg,sub_self]),add_sub_cancel _ _⟩

theorem interpolates (hp : Function.Injective p) (ls : List (Line K))
    (h : Covers p m d ls m 1 0) : Interpolates p m (d+1) := by
  intro f
  have hc : Pairwise (Function.onFun IsCoprime (fun i => pointIdeal (p i) ^ m i)) :=
    fun _ _ e => (apart (hp.ne e)).pow
  obtain ⟨F,hf⟩ := Ideal.exists_forall_sub_mem_ideal hc f
  have hr := covers_all p m d ls m 1 0 (by simp) (fun x G hg => by simpa using hg) h F
  rw [one_mul] at hr
  obtain ⟨G,hG,hg⟩ := hr
  refine ⟨G, ?_, fun i => ?_⟩
  · rcases mem_space.mp hG with rfl | hd
    · simp
    · exact hd
  · simpa using sub_mem (hf i) (hg i)

end Erdos699.JetCover.LineReduction
