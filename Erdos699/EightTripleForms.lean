module

public import Erdos699.EightShortExactData
public import Erdos699.NineWeight
import all Erdos699.EightShortExactData

/-!
# Certificates for four independent Taylor orders

The two tuples need not agree. Each prime selects its own pair of
positions and a separate number of vanishing Taylor coefficients.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Nine Abs Polynomial

set_option Elab.async false
set_option maxHeartbeats 6500000

def Contact (A B D : ℤ[X]) (s t k : ℕ) : Prop :=
  ∀ i < k, jet (form A B D t) s i = 0

def FormData (x y K : Quad) (a b d : ℕ) : Prop :=
  ∃ A B D : ℤ[X], GoodPoly A a ∧ GoodPoly B b ∧ GoodPoly D d ∧
    Contact A B D x.a y.a K.a ∧ Contact A B D x.b y.b K.b ∧
    Contact A B D x.c y.c K.c ∧ Contact A B D x.d y.d K.d

private def vanishing (a b d s t k : ℕ) (u v w : List ℤ) : Bool :=
  (List.range k).all fun i => decide (terms u s i (a+1) +
    t * terms v s i (b+1) + (t:ℤ)^2 * terms w s i (d+1) = 0)

private theorem contact_of_test {s t k a b d : ℕ} {u v w : List ℤ}
    (hu : bounded u a = true) (hv : bounded v b = true) (hw : bounded w d = true)
    (h : vanishing a b d s t k u v w = true) :
    Contact (fromList u a) (fromList v b) (fromList w d) s t k := by
  intro i hi
  rw [jet_form, fromList_jet hu, fromList_jet hv, fromList_jet hw]
  exact of_decide_eq_true ((List.all_eq_true.mp h) i (List.mem_range.mpr hi))

private theorem checkForm {x y K : Quad} {a b d : ℕ} (u v w : List ℤ)
    (hu : bounded u a = true) (hv : bounded v b = true) (hw : bounded w d = true)
    (h₂ : vanishing a b d x.a y.a K.a u v w = true)
    (h₃ : vanishing a b d x.b y.b K.b u v w = true)
    (h₅ : vanishing a b d x.c y.c K.c u v w = true)
    (h₇ : vanishing a b d x.d y.d K.d u v w = true) :
    FormData x y K a b d :=
  ⟨_, _, _, fromList_good hu, fromList_good hv, fromList_good hw,
    contact_of_test hu hv hw h₂, contact_of_test hu hv hw h₃,
    contact_of_test hu hv hw h₅, contact_of_test hu hv hw h₇⟩

end Erdos699.Peaks.Eight.ShortSpan.Three
