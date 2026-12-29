module

public import Erdos699.EightDoubleEngine

/-! # Coverage of the moment-indexed scan -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxHeartbeats 1500000

def FreeBounds (d : ℕ) (A B C D : Row) : Prop :=
  (∀ i ≤ 3, A.get i + B.get i + C.get i + D.get i +
      (if i = 0 then reserve d else 0) ≤ d) ∧
  (∀ i ≤ 3, A.get (3-i) + B.get (4-i) + C.get (6-i) + D.get (7-i) +
      (if i = 0 then reserve d else 0) ≤ d)

theorem free_fit_of_bounds {d : ℕ} {A B C D : Row} (hf : FreeBounds d A B C D) :
    freeFit2 d A B = true ∧ freeFit3 d A B C = true ∧ freeFit d A B C D = true := by
  have a := hf.1 0 (by decide)
  have b := hf.1 1 (by decide)
  have c := hf.1 2 (by decide)
  have u := hf.1 3 (by decide)
  have e := hf.2 0 (by decide)
  have f := hf.2 1 (by decide)
  have g := hf.2 2 (by decide)
  have h := hf.2 3 (by decide)
  simp [Row.get] at a b c u e f g h
  simp only [freeFit2, freeFit3, freeFit, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem apply_scanOne {d : ℕ} {A B C D : Row} {p : FinalTest} {sixth seventh : ℕ → List Row}
    (hs : scanOne sixth seventh d p A = true)
    (hb : allowedRow 4 d B) (hc : C ∈ sixth C.first) (hd : D ∈ seventh (rowKey D))
    (hlo : 14 ≤ A.count+B.count+C.count+D.count)
    (hhi : A.count+B.count+C.count+D.count ≤ 17)
    (hm : C.first+2*A.first = 3*B.first ∧ D.first+3*A.first = 4*B.first ∧
      D.second+2*B.second = A.second+2*C.second)
    (hf : FreeBounds d A B C D) (hp : d = 8 → simplePattern A B C D = true) :
    p A B C D = true := by
  obtain ⟨h2,h3,h4⟩ := free_fit_of_bounds hf
  have h := List.all_eq_true.mp hs B (mem_freeRows (by decide) hb)
  have h6 : 3*B.first-2*A.first = C.first := by omega
  simp only [h2, Bool.not_true, Bool.false_or, h6] at h
  have h' := List.all_eq_true.mp h C hc
  have h7 : 512*(4*B.first-3*A.first) + (A.second+2*C.second-2*B.second) = rowKey D := by
    unfold rowKey
    omega
  simp only [scanThird,h3,Bool.not_true,Bool.false_or,h7] at h'
  have h'' := List.all_eq_true.mp h' D hd
  have h8 : (d == 8 && !(simplePattern A B C D)) = false := by
    by_cases he : d = 8
    · simp [hp he]
    simp [he]
  simpa only [scanLast, decide_eq_false (not_lt_of_ge hlo), decide_eq_false (not_lt_of_ge hhi),
    h4, h8, Bool.not_true, Bool.false_or] using h''

end Erdos699.Peaks.Eight.Quint.Wide
