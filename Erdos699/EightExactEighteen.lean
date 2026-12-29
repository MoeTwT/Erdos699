module

public import Erdos699.EightGeoSignedWideOrigin18
public import Erdos699.EightGeoSignedWideFirst18
public import Erdos699.EightGeoSignedWideCover18R6555
public import Erdos699.EightGeoSignedWideCover18R7555
public import Erdos699.EightHighNineteenAt25

/-! # The only degree-eighteen pattern for any number of marks -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Finset Priced.Full18 SignedMoment MvPolynomial ShortSpan Nine Solo
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

theorem Data.all18 {x m : Quad} (h : Data 18 x m) :
    Quad.LE ⟨4,5,5,6⟩ m ∨ Quad.LE ⟨5,5,5,5⟩ m ∨ Quad.LE ⟨5,6,4,6⟩ m ∨
      Quad.LE ⟨7,3,8,3⟩ m := by
  by_cases hm : m.c ≤ 7
  · rcases h.refine18 hm with p|p|p
    · exact .inl p
    · exact .inr (.inl p)
    · exact .inr (.inr (.inl p))
  have hp := h.degree18
  simp only [HighOrders,Quad.LE] at hp ⊢
  omega

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem exact18 {F : Biv} {μ : GridPt → ℕ} (c : Equation n j 4100 F μ)
    (hd : F.totalDegree = 18) :
    Priced.profile 18 (restrictOrder n j μ) = ⟨18,5,5,5,5⟩ := by
  have ha := limits5102 c hij hj hbad hr
  rw [hd] at ha
  have ho := ha.all18
  have hs := free_rows hij hj hbad (Or.inr (Or.inl hr)) c
  rw [hd] at hs
  have hm := restricted c
  have hn := large hij hj hbad
  simp only [Quad.LE,occupiedOrders] at ho
  rcases ho with ⟨h5,h1,h0,h2⟩|⟨h5,h1,h0,h2⟩|⟨h5,h1,h0,h2⟩|⟨h5,h1,h0,h2⟩
  · exact (no_eighteen_4556_all hij hj hn c.prime hd c.root hm hs h0 h1 h2 h5).elim
  · have hN : (triangleGrid.filter (fun p => 0 < restrictOrder n j μ p)).card ≤ 36 :=
      (card_filter_le _ _).trans (show triangleGrid.card ≤ 36 by decide +kernel)
    have hb := Priced.budget hij hj hn c.prime hd (by decide) c.root hm hs
    obtain ⟨ν,u,v,hu,h⟩ := Priced.ordered hij hj hn c.prime hd (by decide) c.root hm hs hN (by omega)
    have he : Priced.profile 18 (restrictOrder n j μ) = ⟨18,5,5,5,5⟩ ∨
        Priced.profile 18 (restrictOrder n j μ) = ⟨18,6,5,5,5⟩ ∨
        Priced.profile 18 (restrictOrder n j μ) = ⟨18,7,5,5,5⟩ ∨
        Priced.profile 18 (restrictOrder n j μ) = ⟨18,5,5,5,6⟩ := by
      clear * - h0 h1 h2 h5 hb
      unfold occupiedCost at hb
      simp [Priced.profile]
      omega
    rcases he with he|he|he|he
    · exact he
    · rw [he] at h
      exact (complete6555 hu h).elim
    · rw [he] at h
      exact (complete7555 hu h).elim
    · rw [he] at h
      exact (complete5556 hu h).elim
  · exact (no_eighteen_5646_all hij hj hn c.prime hd c.root hm hs h0 h1 h2 h5).elim
  · exact (no_eighteen_7383_all hij hj hn c.prime hd c.root hm hs h0 h1 h2 h5).elim

end Erdos699.Peaks.Eight.Quint.Geo.High
