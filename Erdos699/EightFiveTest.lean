module

public import Erdos699.EightFiveValues
public import Erdos699.EightFiveAxes
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Count

/-!
# Necessary tests for four sections of a quintic

The two known zeros at (0,0) and (1,u) leave one unknown linear
coefficient. Pairwise cross products eliminate it, even when a repeated
point lies on the line through those zeros.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.FiveScan

set_option Elab.async false
set_option maxHeartbeats 1500000

def repeated (t : ℕ) (R : Roots) : List (ℕ × ℕ) :=
  (R.labels.filter fun s => 1 < R.labels.count s).map (fun s => (t,s))

def marked (A B C D : Roots) :=
  repeated 3 A ++ repeated 4 B ++ repeated 6 C ++ repeated 7 D

def equation (A B C D : Roots) (u : ℕ) (p : ℕ × ℕ) : ℤ × ℤ :=
  (Vt A B C D p.1 p.2 - (p.1:ℤ)*V1 A B C D u + ((p.1:ℤ)-1)*V0 A B C D 0,
   (p.2:ℤ) - (p.1:ℤ)*u)

def passes (A B C D : Roots) (u : ℕ) : Bool :=
  lineTest A B C D u &&
    let L := (marked A B C D).map (equation A B C D u)
    L.all fun v => L.all fun w => v.1*w.2 == w.1*v.2

theorem passes_of_equations {A B C D : Roots} {u : ℕ} {K b : ℤ} (hk : K ≠ 0)
    (hl : lineTest A B C D u = true)
    (he : ∀ p ∈ marked A B C D, K * (equation A B C D u p).1 +
      (equation A B C D u p).2 * b = 0) : passes A B C D u = true := by
  rw [passes, hl, Bool.true_and]
  apply List.all_eq_true.mpr
  intro v hv
  apply List.all_eq_true.mpr
  intro w hw
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hw
  have ep := eq_neg_of_add_eq_zero_left (he p hp)
  have eq := eq_neg_of_add_eq_zero_left (he q hq)
  apply beq_iff_eq.mpr
  apply mul_left_cancel₀ hk
  rw [← mul_assoc, ← mul_assoc K, ep,eq]
  ring

end Erdos699.Peaks.Eight.Quint.FiveScan
