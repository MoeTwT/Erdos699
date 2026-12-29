module

public import Erdos699.EightMoreRapid
public import Erdos699.EightWideLineFastProof

/-! # Transferring a direct graph-intersection check to the full check -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false

private theorem transfer_reject {d : ℕ} {w : Grid} (h : (!fastPass d w) = true) :
    quickReject d w = true := by
  have eq : quickReject d w = !(passes d w) := by
    unfold quickReject passes
    cases w.fits d <;> cases w.aligned d false <;> cases w.aligned d true <;> rfl
  rw [eq]
  cases hp : passes d w
  · rfl
  simp [fastPass_of_passes hp] at h

private theorem transfer5 {d n m : ℕ} {v : Grid} (h : rapid5 d n m v = true) :
    fast5 d n m v = true := by
  simp only [rapid5, fast5, each, List.all_eq_true, Bool.or_eq_true] at h ⊢
  exact h.imp_right fun f a ha b hb c hc x hx y hy =>
    (f a ha b hb c hc x hx y hy).imp_right transfer_reject

private theorem transfer2 {d n m budget : ℕ} {v : Grid} (h : rapid2 d n m budget v = true) :
    fast2 d n m budget v = true := by
  simp only [rapid2, fast2, each, List.all_eq_true, Bool.or_eq_true] at h ⊢
  exact fun a ha b hb c hc => (h a ha b hb c hc).imp_right transfer5

private theorem transfer1 {d n m budget : ℕ} {v : Grid} (h : rapid1 d n m budget v = true) :
    fast1 d n m budget v = true := by
  simp only [rapid1, fast1, each, List.all_eq_true, Bool.or_eq_true] at h ⊢
  exact fun a ha b hb => (h a ha b hb).imp_right transfer2

theorem fastOccupied_of_rapid {d : ℕ} {A B C D : Row} (h : rapidOccupied d A B C D = true) :
    fastOccupied d A B C D = true := by
  simp only [rapidOccupied, fastOccupied, each, List.all_eq_true, Bool.or_eq_true] at h ⊢
  exact h.imp_right fun f a ha => (f a ha).imp_right transfer1

end Erdos699.Peaks.Eight.Quint.Wide
