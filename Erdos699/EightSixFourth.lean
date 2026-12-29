module

public import Erdos699.EightCentralRoot
public import Erdos699.EightExtendedFree
public import Erdos699.EightThreeEach

/-! # Placement 5102 forces four strong marks on the sixth row -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive
open Finset ShortSpan Geo.High
set_option Elab.async false
set_option maxHeartbeats 1200000

theorem six_four {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    4 ≤ (rowPoints n j 6).card := by
  by_contra! h
  have he : (rowPoints n j 6).card = 3 :=
    (Nat.le_of_lt_succ h).antisymm (three_each hij hj hbad hr (by decide))
  obtain ⟨F,hf,lo,hi,hb,hz⟩ := central_six_root hij hj hbad hr he
  obtain ⟨μ,hm,hs,hc⟩ := free_twentyseven hij hj hbad hr hf lo hi hb hz
  apply Geo.no_central_six hij hf rfl lo hz hm hs
  simpa only [six_triple hij hj hbad hr he] using hc 6 (by decide)

end Erdos699.Peaks.Eight.Quint.TwentyFive
