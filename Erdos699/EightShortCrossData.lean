module

public import Erdos699.EightShortExactData
import all Erdos699.EightShortExactData

/-!
# Interpolation at the four pairs of distinct placements

The two placements agree at zero and one. They exchange the positions
two and six, so the same four pairs apply in both directions.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan
open Abs Polynomial

set_option Elab.async false
set_option maxHeartbeats 2000000

def CrossData (k a b d : ℕ) : Prop :=
  ∃ A B D : ℤ[X], GoodPoly A a ∧ GoodPoly B b ∧ GoodPoly D d ∧
    ∀ s t : ℕ, ((s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) ∨
      (s = 2 ∧ t = 6) ∨ (s = 6 ∧ t = 2)) →
        ∀ i < k, jet (form A B D t) s i = 0

private def crossContacts (a b d s t k : ℕ) (u v w : List ℤ) : Bool :=
  (List.range k).all fun i => decide (terms u s i (a+1) +
    t * terms v s i (b+1) + (t:ℤ)^2 * terms w s i (d+1) = 0)

private theorem crossChecked {k a b d : ℕ} (u v w : List ℤ)
    (hu : bounded u a = true) (hv : bounded v b = true) (hw : bounded w d = true)
    (h₀ : crossContacts a b d 0 0 k u v w = true) (h₁ : crossContacts a b d 1 1 k u v w = true)
    (h₂ : crossContacts a b d 2 6 k u v w = true) (h₆ : crossContacts a b d 6 2 k u v w = true) :
    CrossData k a b d := by
  refine ⟨_,_,_,fromList_good hu, fromList_good hv, fromList_good hw, ?_⟩
  intro s t hs i hi
  have h : crossContacts a b d s t k u v w = true := by
    rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₆
  rw [jet_form, fromList_jet hu, fromList_jet hv, fromList_jet hw]
  exact of_decide_eq_true ((List.all_eq_true.mp h) i (List.mem_range.mpr hi))

theorem cross₂ : CrossData 2 4 2 0 := by
  apply crossChecked
    [0,0,89,-32,2]
    [56,-174,42]
    [17]
  all_goals decide +kernel

theorem cross₃ : CrossData 3 7 4 0 := by
  apply crossChecked
    [0,0,0,318039754304,-330713979109,111040324284,-15497367640,774933542]
    [172809692336,-495263746872,269589024216,-53725768346,4589426657]
    [18357706628]
  all_goals decide +kernel

theorem cross₄ : CrossData 4 10 5 0 := by
  apply crossChecked
    [0,0,0,0,98852407480,-177697982616,125185158136,-42773159154,7624117926,-689209499,24997088]
    [-15133771744,82516215888,-185189280912,151828471608,-53401443582,6464825013]
    [2388654368]
  all_goals decide +kernel

theorem cross₆ : CrossData 6 14 8 1 := by
  apply crossChecked
    [0,0,0,0,0,0,4268240548562476548384,-8197797838401445249568,6732388778837497730799,
     -3045728130870005827155,831733463700924782627,-141161549162475112761,14617733557376585433,
     -847938487027835189,21162859924395105]
    [2414355394461061675008,-12737524179346313122496,29827844590056293402496,-37017458478594465511248,
     24202004313254686319520,-8736590008559361514356,1677164683341013805064,-152662475845088320731,
     4701513593944138668]
    [-318822975819392109504,375521392860375219904]
  all_goals decide +kernel

end Erdos699.Peaks.Eight.ShortSpan
