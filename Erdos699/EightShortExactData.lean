module

public import Erdos699.EightShortExact

/-!
# Exact coefficients for short spans

A finite check of the Taylor expansion certifies each polynomial. The
calculation uses only integer arithmetic on the given coefficient lists.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan
open Abs Polynomial Finset

set_option Elab.async false
set_option maxHeartbeats 2000000

private def fromList (v : List ℤ) (d : ℕ) : ℤ[X] :=
  ofFn (d+1) fun j => v.getD j.val 0

private def bounded (v : List ℤ) (d : ℕ) : Bool :=
  decide (0 < v.getD d 0) &&
    (List.range (d+1)).all fun i => decide ((v.getD i 0).natAbs ≤ 2^100)

private theorem fromList_coeff (v : List ℤ) {d i : ℕ} (hi : i < d+1) :
    (fromList v d).coeff i = v.getD i 0 :=
  ofFn_coeff_eq_val_of_lt (fun j => v.getD j.val 0) hi

private theorem fromList_good {v : List ℤ} {d : ℕ} (h : bounded v d = true) :
    GoodPoly (fromList v d) d := by
  simp only [bounded, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _), ?_, ?_⟩
  · rw [fromList_coeff v (by omega : d < d+1)]
    exact h.1
  · intro i
    by_cases hi : i < d+1
    · rw [fromList_coeff v hi]
      exact h.2 i hi
    · rw [fromList, ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi)]
      exact Nat.zero_le _

private def terms (v : List ℤ) (s i : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => terms v s i j + (j.choose i:ℤ) * v.getD j 0 * (s:ℤ)^(j-i)

private theorem terms_eq (v : List ℤ) (s i t : ℕ) :
    terms v s i t = ∑ j ∈ range t, (j.choose i:ℤ) * v.getD j 0 * (s:ℤ)^(j-i) := by
  induction t with
  | zero => simp [terms]
  | succ t ih => rw [terms, ih, sum_range_succ]

private theorem fromList_jet {v : List ℤ} {d : ℕ} (h : bounded v d = true) (s i : ℕ) :
    jet (fromList v d) s i = terms v s i (d+1) := by
  have hp := fromList_good h
  have he : (fromList v d).natDegree = d :=
    le_antisymm hp.1 (le_natDegree_of_ne_zero hp.2.1.ne')
  rw [jet_sum, he, terms_eq]
  exact sum_congr rfl fun j hj => by rw [fromList_coeff v (mem_range.mp hj)]

private def contacts (a b d s k : ℕ) (u v w : List ℤ) : Bool :=
  (List.range k).all fun i => decide (terms u s i (a+1) +
    s * terms v s i (b+1) + (s:ℤ)^2 * terms w s i (d+1) = 0)

private theorem checked {k₀ k a b d : ℕ} (u v w : List ℤ)
    (hu : bounded u a = true) (hv : bounded v b = true) (hw : bounded w d = true)
    (h₀ : contacts a b d 0 k₀ u v w = true) (h₁ : contacts a b d 1 k u v w = true)
    (h₂ : contacts a b d 2 k u v w = true) (h₆ : contacts a b d 6 k u v w = true) :
    ExactData k₀ k a b d := by
  refine ⟨_,_,_,fromList_good hu, fromList_good hv, fromList_good hw, ?_⟩
  intro s hs i hi
  have h : contacts a b d s (if s = 0 then k₀ else k) u v w = true := by
    rcases hs with rfl|rfl|rfl|rfl
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₆
  rw [jet_form, fromList_jet hu, fromList_jet hv, fromList_jet hw]
  exact of_decide_eq_true ((List.all_eq_true.mp h) i (List.mem_range.mpr hi))

theorem exact₁ : ExactData 3 3 7 4 1 := by
  apply checked
    [0,0,0,148731,-207873,81621,-11051,525]
    [175188,-451512,352287,-71954,525]
    [-17012,525]
  all_goals decide +kernel

theorem exact₂ : ExactData 4 4 9 5 1 := by
  apply checked
    [0,0,0,0,-277230240,307943412,-100704884,11840806,-523844,2301]
    [489113088,-1259554416,1629267264,-837492936,123934384,5369]
    [-199052224,112451920]
  all_goals decide +kernel

theorem exact₃ : ExactData 5 5 12 6 0 := by
  apply checked
    [0,0,0,0,0,267490091484000,48253296365120,-504671752304280,398816837106105,-131833246547640,
     21239920916379,-1701181874880,54585013775]
    [930418328932800,-5631214990475520,12387075153464880,-13930098900094080,8065294786856340,
     -2276122700291088,245691843625305]
    [111307927822784]
  all_goals decide +kernel

theorem exact₄ : ExactData 6 6 15 8 1 := by
  apply checked
    [0,0,0,0,0,0,-12639728467196754629593888,29702241309955132691476704,-29762433809684775910405695,
     16675333491237437196525345,-5805441481556300625748707,1315263896033585155124103,
     -195419521513286078557549,18404562108738026843055,-997385099923453716705,23698412840728866240]
    [-7245553965421901598497280,48290520485909585707483968,-123559537880879282676259584,
     166735614158740937008062000,-123557201940609682296891840,50063989294423787821262124,
     -10284963583575705384408048,841455402952317352056429,23698412840728866240]
    [-591615661062430491353152,23698412840728866240]
  all_goals decide +kernel

end Erdos699.Peaks.Eight.ShortSpan
