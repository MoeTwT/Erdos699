module

public import Erdos699.Eight025Fifteen
public import Erdos699.Eight025CubicSupport

/-!
# Three rich rows and two more labels without a prime-count hypothesis

Two rows cannot both be paid for by two labels. The remaining three
therefore supply three large gcds each. Even a row that can be covered
by two labels has a pair of distinct labels with large gcds.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Cubic025
open Finset ShortSpan

set_option Elab.async false
set_option maxHeartbeats 240000
set_option exponentiation.threshold 5000

private theorem select_three {P : ℕ → Prop}
    (h : ∀ t ∈ ({3,4,6,7} : Finset ℕ), ∀ u ∈ ({3,4,6,7} : Finset ℕ),
      t ≠ u → P t → ¬P u) :
    ∃ t u v w : ℕ, ordering t u v w ∧
      t ∈ ({3,4,6,7} : Finset ℕ) ∧ u ∈ ({3,4,6,7} : Finset ℕ) ∧
      v ∈ ({3,4,6,7} : Finset ℕ) ∧ w ∈ ({3,4,6,7} : Finset ℕ) ∧ w < 8 ∧
      ¬P t ∧ ¬P u ∧ ¬P v := by
  by_cases h3 : P 3
  · exact ⟨4,6,7,3,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩))),
      by decide, by decide, by decide, by decide, by decide,
      h 3 (by decide) 4 (by decide) (by decide) h3,
      h 3 (by decide) 6 (by decide) (by decide) h3,
      h 3 (by decide) 7 (by decide) (by decide) h3⟩
  by_cases h4 : P 4
  · exact ⟨3,6,7,4,Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩)),
      by decide, by decide, by decide, by decide, by decide,h3,
      h 4 (by decide) 6 (by decide) (by decide) h4,
      h 4 (by decide) 7 (by decide) (by decide) h4⟩
  by_cases h6 : P 6
  · exact ⟨3,4,7,6,Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩),
      by decide, by decide, by decide, by decide, by decide,h3,h4,
      h 6 (by decide) 7 (by decide) (by decide) h6⟩
  exact ⟨3,4,6,7,Or.inl ⟨rfl,rfl,rfl,rfl⟩,
      by decide, by decide, by decide, by decide, by decide,h3,h4,h6⟩

theorem rich_order {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    ∃ (t u v w : ℕ) (A B C : Tri) (e f : ℕ),
      ordering t u v w ∧ Rich n j t A ∧ Rich n j u B ∧ Rich n j v C ∧
      e < f ∧ f ≤ w ∧ 2^150 < Nat.gcd (n-w) (j-e) ∧ 2^150 < Nat.gcd (n-w) (j-f) := by
  obtain ⟨t,u,v,w,ho,htm,hum,hvm,hwm,hw,ht,hu,hv⟩ := select_three (P:=Conic025.Paid n j)
    (fun _ ht _ hu hne ↦ Conic025.not_both_paid hij hj hbad hr ht hu hne)
  obtain ⟨A,ha⟩ := rich_of_not_paid (t:=t) hij hj hbad hr htm ht
  obtain ⟨B,hb⟩ := rich_of_not_paid (t:=u) hij hj hbad hr hum hu
  obtain ⟨C,hc⟩ := rich_of_not_paid (t:=v) hij hj hbad hr hvm hv
  have hf := Conic025.free hr hwm
  obtain ⟨e,he,_,hge⟩ := Conic025.thick_other hij hj hbad hw hf (Nat.zero_le _)
  obtain ⟨f,hf,hfe,hgf⟩ := Conic025.thick_other hij hj hbad hw hf he
  have small : (2:ℕ)^150 ≤ 2^2000 := by decide
  rcases lt_or_gt_of_ne hfe with h|h
  · exact ⟨t,u,v,w,A,B,C,f,e,ho,ha,hb,hc,h,he,small.trans_lt hgf,small.trans_lt hge⟩
  exact ⟨t,u,v,w,A,B,C,e,f,ho,ha,hb,hc,h,hf,small.trans_lt hge,small.trans_lt hgf⟩

end Erdos699.Peaks.Eight.Cubic025
