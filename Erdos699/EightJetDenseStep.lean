module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Data.Nat.ModEq

/-!
# One layer of monomial reductions suffices

If every monomial of degree d+1 has the same jets as a polynomial of
degree at most d, multiplication by either coordinate preserves the
representable classes.  This replaces long lists of exceptional powers
in dense interpolation systems by d+2 checks.
-/

@[expose] public section
namespace Erdos699.JetCover.LineReduction
open MvPolynomial Finset Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {K ι : Type} [Field K]

theorem represented_all (p : ι → Fin 2 → K) (m : ι → ℕ) (d : ℕ)
    (h : ∀ j < d+2, X 0 ^ (d+1-j) * X 1 ^ j ∈ represented p m d)
    (F : Plane K) : F ∈ represented p m d := by
  have step_one (G : Plane K) (hg : G.totalDegree ≤ d+1) :
      G ∈ represented p m d := by
    rw [MvPolynomial.as_sum G]
    refine Submodule.sum_mem _ fun e he => ?_
    have ht := (le_totalDegree he).trans hg
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at ht
    by_cases hm : e 0 + e 1 ≤ d
    · apply represented_of_degree
      apply (totalDegree_monomial_le ..).trans
      rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    have hx := h (e 1) (by omega)
    rw [show d+1-e 1 = e 0 by omega] at hx
    rw [monomial_fin_two, mul_assoc, ← smul_eq_C_mul]
    exact (represented p m d).smul_mem _ hx
  induction F using MvPolynomial.induction_on with
  | C c => exact represented_of_degree p m d (by simp)
  | add F G hF hG => exact add_mem hF hG
  | mul_X F i hF =>
    obtain ⟨G,hG,he⟩ := hF
    have hg : G.totalDegree ≤ d := by
      rcases mem_space.mp hG with rfl | ht
      · simp
      exact Nat.le_of_lt_succ ht
    obtain ⟨A,hA,ha⟩ := step_one (G * X i)
      ((totalDegree_mul _ _).trans (add_le_add hg (by simp)))
    refine ⟨A,hA,fun r => ?_⟩
    have hr := add_mem (Ideal.mul_mem_right (X i) _ (he r)) (ha r)
    rwa [sub_mul,sub_add_sub_cancel] at hr

theorem dense_interpolates (p d : ℕ) [Fact p.Prime] (S : Sites) (ls : List ℕ)
    (req : List (ℕ × ℕ)) (hs : checkSchedule p d S ls req = true)
    (h : ∀ j ∈ List.range (d+2), X 0 ^ (d+1-j) * X 1 ^ j ∈
      represented (fun i z => (coords S i z : ZMod p)) (orders S) d) :
    Interpolates (fun i z => (coords S i z : ZMod p)) (orders S) (d+1) :=
  scheduled p d S ls req hs fun _ _ =>
    represented_all _ _ d (fun j hj => h j (List.mem_range.mpr hj)) _

/-- The digit test only uses the low h*r*r bits. -/
private theorem low_test {p h r A : ℕ}
    (ht : testDigits p h r (A &&& (2^(h*(r*r))-1)) = true) :
    testDigits p h r A = true := by
  simp only [testDigits, List.all_eq_true, beq_iff_eq, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow] at ht ⊢
  intro i hi
  have hpow : 2^(h*i) * 2^h ∣ (2 : ℕ)^(h*(r*r)) := by
    rw [← pow_add, ← Nat.mul_succ]
    exact pow_dvd_pow _ (Nat.mul_le_mul_left h (List.mem_range.mp hi))
  have hmod := ht i hi
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hpow,
    Nat.mod_mul_right_div_self] at hmod
  exact hmod

private theorem eval_mono_dense (F : NatPlane) (x y : Fin 2 → ℕ) (h : ∀ j, x j ≤ y j) :
    eval x F ≤ eval y F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G ihF ihG => simpa only [map_add] using Nat.add_le_add ihF ihG
  | mul_X F j ihF => simpa only [map_mul, eval_X] using Nat.mul_le_mul ihF (h j)

/-- Reduce each Horner step before continuing to the next coefficient. -/
def shortFold {α : Type} (n u a : ℕ) (f : α → ℕ) (l : List α) : ℕ :=
  l.foldr (fun c z => step u a (f c) z &&& (2^n-1)) 0

private theorem shortFold_mod {α : Type} (n u a : ℕ) (f g : α → ℕ)
    (h : ∀ c, Nat.ModEq (2^n) (f c) (g c)) (l : List α) :
    Nat.ModEq (2^n) (shortFold n u a f l) (l.foldr (fun c z => step u a (g c) z) 0) := by
  unfold shortFold
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.foldr_cons, List.foldr_cons, Nat.and_two_pow_sub_one_eq_mod]
    apply (Nat.mod_modEq _ _).trans
    rw [step, step, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    exact ((ih.mul_right _).add (ih.mul_right _)).add (h c)

def shortHorner (m : Table) (n u v a b : ℕ) : ℕ :=
  shortFold n u a (shortFold n v b id) m

theorem shortHorner_mod (m : Table) (n u v a b : ℕ) :
    Nat.ModEq (2^n) (shortHorner m n u v a b) (horner m u v a b) :=
  shortFold_mod n u a (shortFold n v b id) (fun row : List ℕ => row.foldr (step v b) 0)
    (fun row => shortFold_mod n v b id id (fun _ => Nat.ModEq.refl _) row) m

/-- One height bound at the upper-right corner works for all the centres. -/
def boundedJets (p : ℕ) (S : Sites) (E : Evaluation) (L : ℕ → Evaluation) : Bool :=
  let h := (E 0 0 7 7).log2 + 1
  S.all fun z =>
    let r := z.2.2
    decide (z.1 ≤ 7 ∧ z.2.1 ≤ 7) &&
      testDigits p h r ((L (h*(r*r)) (h*r) (h*(r+1)) z.1 z.2.1) &&& (2^(h*(r*r))-1))

theorem boundedJets_sound {p : ℕ} [Fact p.Prime] (S : Sites) (F : NatPlane)
    {E : Evaluation} (he : ∀ u v a b, E u v a b = eval ![2^u+a,2^v+b] F)
    {L : ℕ → Evaluation} (hm : ∀ n u v a b, Nat.ModEq (2^n) (L n u v a b) (E u v a b))
    (ht : boundedJets p S E L = true) (j : Fin S.length) :
    modulo p F ∈ pointIdeal (fun i => (coords S j i : ZMod p)) ^ orders S j := by
  let H := (E 0 0 7 7).log2 + 1
  have hz := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ht S[j] (List.getElem_mem _))
  have hb : S[j].1 ≤ 7 ∧ S[j].2.1 ≤ 7 := of_decide_eq_true hz.1
  apply testDigits_sound (h:=H)
  · have hl : E 0 0 7 7 < 2^H := Nat.lt_log2_self
    rw [he] at hl
    refine lt_of_le_of_lt (eval_mono_dense _ _ _ ?_) hl
    intro i
    fin_cases i
    · exact Nat.add_le_add_left hb.1 1
    · exact Nat.add_le_add_left hb.2 1
  · have hc (n u v a b : ℕ) : (L n u v a b &&& (2^n-1)) = (E u v a b &&& (2^n-1)) := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
      exact hm _ _ _ _ _
    have hh : testDigits p H (orders S j)
        (E (H*orders S j) (H*(orders S j+1)) S[j].1 S[j].2.1) = true := by
      apply low_test
      rw [← hc]
      exact hz.2
    rw [he, show (![2^(H*orders S j)+S[j].1,2^(H*(orders S j+1))+S[j].2.1] : Fin 2 → ℕ) =
      (fun i => (![2^(H*orders S j),2^(H*(orders S j+1))] : Fin 2 → ℕ) i + coords S j i)
      by funext i; fin_cases i <;> rfl] at hh
    exact hh

noncomputable def monomialNat (p d i : ℕ) (m : Table) : NatPlane :=
  X 0 ^ (d+1-i) * X 1 ^ i + C (p-1) * tableNat m

def monomialEval (p d i : ℕ) (m : Table) (u v a b : ℕ) : ℕ :=
  (2^u+a)^(d+1-i) * (2^v+b)^i + (p-1) * horner m u v a b

def shortMonomial (p d i : ℕ) (m : Table) (n u v a b : ℕ) : ℕ :=
  (2^u+a)^(d+1-i) * (2^v+b)^i + (p-1) * shortHorner m n u v a b

private theorem shortMonomial_mod (p d i : ℕ) (m : Table) (n u v a b : ℕ) :
    Nat.ModEq (2^n) (shortMonomial p d i m n u v a b) (monomialEval p d i m u v a b) :=
  (Nat.ModEq.refl _).add ((shortHorner_mod m n u v a b).mul_left _)

private theorem monomial_mod (p d i : ℕ) [Fact p.Prime] (m : Table) :
    modulo p (monomialNat p d i m) =
      X 0 ^ (d+1-i) * X 1 ^ i - polyTable p m := by
  have hp := (Fact.out : p.Prime).one_lt
  have hs : ((p-1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hc : modulo p (C (p-1)) = -1 := by
    rw [modulo, map_C]
    change C ((p-1 : ℕ) : ZMod p) = (-1 : Plane (ZMod p))
    rw [hs, map_neg, map_one]
  rw [monomialNat, map_add, map_mul, map_mul, map_pow, map_pow, hc, modulo_table]
  simp [modulo, sub_eq_add_neg]

theorem monomial_witness {p d : ℕ} [Fact p.Prime] {S : Sites} {i : ℕ} (m : Table)
    (h : (fits d m && boundedJets p S (monomialEval p d i m) (shortMonomial p d i m)) = true) :
    X 0 ^ (d+1-i) * X 1 ^ i ∈
      represented (fun j z => (coords S j z : ZMod p)) (orders S) d := by
  obtain ⟨hd,ht⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨polyTable p m, fits_sound hd, fun j => ?_⟩
  rw [← monomial_mod]
  exact boundedJets_sound S _ (by intros; simp [monomialEval, monomialNat, horner_eq])
    (shortMonomial_mod p d i m) ht j

end Erdos699.JetCover.LineReduction
