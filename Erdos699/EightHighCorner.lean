module

public import Erdos699.EightHighData

/-! # A joint cap excluding two borderline patterns in degrees sixteen and nineteen -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Nine

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 60000

theorem Data.corner {x m : Quad} {d : ℕ} (h : Data d x m)
    (hb : 772367 ≤ x.b) (hc : 613105 ≤ x.c) : False := by
  have ha : x.a < 666231 := by
    by_contra! hn
    exact h.exclude 78 ⟨666231,746800,0,0⟩ (by decide +kernel)
      ⟨hn,show 746800 ≤ x.b by omega,Nat.zero_le _,Nat.zero_le _⟩
  have hb' : x.b < 799122 := by
    by_contra! hn
    exact h.exclude 30 ⟨0,799122,587959,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hn,show 587959 ≤ x.c by omega,Nat.zero_le _⟩
  have hc' : x.c < 625816 := by
    by_contra! hn
    exact h.exclude 669 ⟨0,751192,625816,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,show 751192 ≤ x.b by omega,hn,Nat.zero_le _⟩
  have hd : x.d < 734652 := by
    by_contra! hn
    exact h.exclude 48 ⟨0,0,608171,734652⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,show 608171 ≤ x.c by omega,hn⟩
  have h1 := h.h1
  simp only [Quad.dot] at h1
  exact h.exclude 716 ⟨0,790000,620670,0⟩ (by decide +kernel)
    ⟨Nat.zero_le _,show 790000 ≤ x.b by omega,show 620670 ≤ x.c by omega,Nat.zero_le _⟩

end Erdos699.Peaks.Eight.Quint.Geo.High
