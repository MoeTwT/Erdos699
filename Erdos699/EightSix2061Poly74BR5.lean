module

public import Erdos699.EightSix2061Poly74BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinates 5 through 7 for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Six2061.P74
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private theorem check50 : Dense.widePack P 794 8 5 0 0 = Dense.widePack Q 794 8 5 0 0 := by
  decide +kernel

private theorem check51 : Dense.widePack P 794 2 5 1 0 = Dense.widePack Q 794 2 5 1 0 := by
  decide +kernel

private theorem check52 : Dense.widePack P 794 12 5 2 0 = Dense.widePack Q 794 12 5 2 0 := by
  decide +kernel

theorem rowB5 : Signed.testRow P Q 794 m axis 5 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 3 := ht
  interval_cases t
  · exact Or.inr check50
  · exact Or.inr check51
  · exact Or.inr check52

private theorem check61 : Dense.widePack P 794 3 6 1 0 = Dense.widePack Q 794 3 6 1 0 := by
  decide +kernel

theorem rowB6 : Signed.testRow P Q 794 m axis 6 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 2 := ht
  interval_cases t
  · exact Or.inl (by decide)
  · exact Or.inr check61

theorem rowB7 : Signed.testRow P Q 794 m axis 7 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 1 := ht
  interval_cases t
  · exact Or.inl (by decide)

end Erdos699.Peaks.Eight.Six2061.P74
