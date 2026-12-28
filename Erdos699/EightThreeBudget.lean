module

public import Erdos699.NineWeight

/-!
# A common lower envelope for three placements

Write h for the integral part of the logarithmic span. The orders at
2 and 3 are p, those at 5 and 7 are q. The middle degree is d.
Keeping a factor m in the height estimate requires two endpoint
comparisons instead of rounding m up to a power of n.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ShortSpan
open Nine

def ThreeBounds (x : Quad) : Prop :=
  590000 ≤ x.a ∧ 599000 ≤ x.b ∧ 553000 ≤ x.c ∧
  522000 ≤ x.d ∧ 2726000 ≤ x.sum ∧ 1257000 ≤ x.a+x.b ∧
  1155000 ≤ x.a+x.c ∧ 1263000 ≤ x.b+x.c ∧ 1975000 ≤ x.a+x.b+x.c ∧
  1276000 ≤ x.a+x.d ∧ 1209000 ≤ x.b+x.d ∧ 1923000 ≤ x.a+x.b+x.d ∧
  1225000 ≤ x.c+x.d ∧ 1992000 ≤ x.a+x.c+x.d ∧ 1887000 ≤ x.b+x.c+x.d

namespace Three

def Schedule (h p q d : ℕ) : Prop :=
  ∃ u : ℕ, (h = 10 + 3*u ∧ p = h+2 ∧ q = h+1 ∧ d = h+5+u+h/200) ∨
    (h = 11 + 3*u ∧ p = h+2 ∧ q = h+2 ∧ d = h+6+u+h/200) ∨
    (h = 12 + 3*u ∧ p = h+1 ∧ q = h+1 ∧ d = h+5+u+h/200)

theorem schedule {h : ℕ} (hl : 10 ≤ h) : ∃ p q d, Schedule h p q d := by
  let u := (h-10)/3
  have hcases : h = 10 + 3*u ∨ h = 11 + 3*u ∨ h = 12 + 3*u := by unfold u; omega
  rcases hcases with he|he|he
  · exact ⟨_,_,_,u,Or.inl ⟨he,rfl,rfl,rfl⟩⟩
  · exact ⟨_,_,_,u,Or.inr (Or.inl ⟨he,rfl,rfl,rfl⟩)⟩
  · exact ⟨_,_,_,u,Or.inr (Or.inr ⟨he,rfl,rfl,rfl⟩)⟩

theorem Schedule.bounds {h p q d : ℕ} (hs : Schedule h p q d) :
    10 ≤ h ∧ h+1 ≤ q ∧ q ≤ p ∧ h+3 ≤ d ∧ d ≤ 2*h := by
  obtain ⟨u,hu⟩ := hs
  omega

theorem capacity {h p q d : ℕ} (hs : Schedule h p q d) :
    16016 * (p+p+q+q) < 16000 * ((d+h+1)+(d+1)+(d-h-1+1)) := by
  obtain ⟨u,hu⟩ := hs
  omega

set_option maxHeartbeats 1400000

theorem budget0 {h p q d i j : ℕ} (hs : Schedule h p q d) (hi : i < h/125+3)
    (hl : h ≤ j) (hu : j ≤ h+1) :
    1000000*(d-i)+161*h+j*1000000 ≤
      (q-i)*0 + (p-q)*0 + j*2726000 := by
  obtain ⟨u,hw⟩ := hs
  by_cases hc : h < 125
  · have h₁ : h/125 = 0 := Nat.div_eq_of_lt hc
    have h₂ : h/200 = 0 := Nat.div_eq_of_lt (by omega)
    rw [h₁] at hi
    rw [h₂] at hw
    rcases hw with hw|hw|hw <;> omega
  rcases hw with hw|hw|hw <;> omega

theorem budget1 {h p q d i j : ℕ} (hs : Schedule h p q d) (hi : i < h/125+3)
    (hl : h ≤ j) (hu : j ≤ h+1) :
    1000000*(d-i)+161*h+j*1000000 ≤
      (q-i)*590000 + (p-q)*590000 + j*1887000 := by
  obtain ⟨u,hw⟩ := hs
  by_cases hc : h < 125
  · have h₁ : h/125 = 0 := Nat.div_eq_of_lt hc
    have h₂ : h/200 = 0 := Nat.div_eq_of_lt (by omega)
    rw [h₁] at hi
    rw [h₂] at hw
    rcases hw with hw|hw|hw <;> omega
  rcases hw with hw|hw|hw <;> omega

theorem budget2 {h p q d i j : ℕ} (hs : Schedule h p q d) (hi : i < h/125+3)
    (hl : h ≤ j) (hu : j ≤ h+1) :
    1000000*(d-i)+161*h+j*1000000 ≤
      (q-i)*599000 + (p-q)*599000 + j*1992000 := by
  obtain ⟨u,hw⟩ := hs
  by_cases hc : h < 125
  · have h₁ : h/125 = 0 := Nat.div_eq_of_lt hc
    have h₂ : h/200 = 0 := Nat.div_eq_of_lt (by omega)
    rw [h₁] at hi
    rw [h₂] at hw
    rcases hw with hw|hw|hw <;> omega
  rcases hw with hw|hw|hw <;> omega

theorem budget3 {h p q d i j : ℕ} (hs : Schedule h p q d) (hi : i < h/125+3)
    (hl : h ≤ j) (hu : j ≤ h+1) :
    1000000*(d-i)+161*h+j*1000000 ≤
      (q-i)*1257000 + (p-q)*1257000 + j*1225000 := by
  obtain ⟨u,hw⟩ := hs
  by_cases hc : h < 125
  · have h₁ : h/125 = 0 := Nat.div_eq_of_lt hc
    have h₂ : h/200 = 0 := Nat.div_eq_of_lt (by omega)
    rw [h₁] at hi
    rw [h₂] at hw
    rcases hw with hw|hw|hw <;> omega
  rcases hw with hw|hw|hw <;> omega

theorem budget4 {h p q d i j : ℕ} (hs : Schedule h p q d) (hi : i < h/125+3)
    (hl : h ≤ j) (hu : j ≤ h+1) :
    1000000*(d-i)+161*h+j*1000000 ≤
      (q-i)*553000 + (p-q)*0 + j*1923000 := by
  obtain ⟨u,hw⟩ := hs
  by_cases hc : h < 125
  · have h₁ : h/125 = 0 := Nat.div_eq_of_lt hc
    have h₂ : h/200 = 0 := Nat.div_eq_of_lt (by omega)
    rw [h₁] at hi
    rw [h₂] at hw
    rcases hw with hw|hw|hw <;> omega
  rcases hw with hw|hw|hw <;> omega

theorem budget5 {h p q d i j : ℕ} (hs : Schedule h p q d) (hi : i < h/125+3)
    (hl : h ≤ j) (hu : j ≤ h+1) :
    1000000*(d-i)+161*h+j*1000000 ≤
      (q-i)*1155000 + (p-q)*590000 + j*1209000 := by
  obtain ⟨u,hw⟩ := hs
  by_cases hc : h < 125
  · have h₁ : h/125 = 0 := Nat.div_eq_of_lt hc
    have h₂ : h/200 = 0 := Nat.div_eq_of_lt (by omega)
    rw [h₁] at hi
    rw [h₂] at hw
    rcases hw with hw|hw|hw <;> omega
  rcases hw with hw|hw|hw <;> omega

theorem budget6 {h p q d i j : ℕ} (hs : Schedule h p q d) (hi : i < h/125+3)
    (hl : h ≤ j) (hu : j ≤ h+1) :
    1000000*(d-i)+161*h+j*1000000 ≤
      (q-i)*1263000 + (p-q)*599000 + j*1276000 := by
  obtain ⟨u,hw⟩ := hs
  by_cases hc : h < 125
  · have h₁ : h/125 = 0 := Nat.div_eq_of_lt hc
    have h₂ : h/200 = 0 := Nat.div_eq_of_lt (by omega)
    rw [h₁] at hi
    rw [h₂] at hw
    rcases hw with hw|hw|hw <;> omega
  rcases hw with hw|hw|hw <;> omega

theorem budget7 {h p q d i j : ℕ} (hs : Schedule h p q d) (hi : i < h/125+3)
    (hl : h ≤ j) (hu : j ≤ h+1) :
    1000000*(d-i)+161*h+j*1000000 ≤
      (q-i)*1975000 + (p-q)*1257000 + j*522000 := by
  obtain ⟨u,hw⟩ := hs
  by_cases hc : h < 125
  · have h₁ : h/125 = 0 := Nat.div_eq_of_lt hc
    have h₂ : h/200 = 0 := Nat.div_eq_of_lt (by omega)
    rw [h₁] at hi
    rw [h₂] at hw
    rcases hw with hw|hw|hw <;> omega
  rcases hw with hw|hw|hw <;> omega

theorem budget8 {h p q d i j : ℕ} (hs : Schedule h p q d) (hi : i < h/125+3)
    (hl : h ≤ j) (hu : j ≤ h+1) :
    1000000*(d-i)+161*h+j*1000000 ≤
      (q-i)*522000 + (p-q)*0 + j*1975000 := by
  obtain ⟨u,hw⟩ := hs
  by_cases hc : h < 125
  · have h₁ : h/125 = 0 := Nat.div_eq_of_lt hc
    have h₂ : h/200 = 0 := Nat.div_eq_of_lt (by omega)
    rw [h₁] at hi
    rw [h₂] at hw
    rcases hw with hw|hw|hw <;> omega
  rcases hw with hw|hw|hw <;> omega

theorem budget9 {h p q d i j : ℕ} (hs : Schedule h p q d) (hi : i < h/125+3)
    (hl : h ≤ j) (hu : j ≤ h+1) :
    1000000*(d-i)+161*h+j*1000000 ≤
      (q-i)*1276000 + (p-q)*590000 + j*1263000 := by
  obtain ⟨u,hw⟩ := hs
  by_cases hc : h < 125
  · have h₁ : h/125 = 0 := Nat.div_eq_of_lt hc
    have h₂ : h/200 = 0 := Nat.div_eq_of_lt (by omega)
    rw [h₁] at hi
    rw [h₂] at hw
    rcases hw with hw|hw|hw <;> omega
  rcases hw with hw|hw|hw <;> omega

theorem budget10 {h p q d i j : ℕ} (hs : Schedule h p q d) (hi : i < h/125+3)
    (hl : h ≤ j) (hu : j ≤ h+1) :
    1000000*(d-i)+161*h+j*1000000 ≤
      (q-i)*1209000 + (p-q)*599000 + j*1155000 := by
  obtain ⟨u,hw⟩ := hs
  by_cases hc : h < 125
  · have h₁ : h/125 = 0 := Nat.div_eq_of_lt hc
    have h₂ : h/200 = 0 := Nat.div_eq_of_lt (by omega)
    rw [h₁] at hi
    rw [h₂] at hw
    rcases hw with hw|hw|hw <;> omega
  rcases hw with hw|hw|hw <;> omega

theorem budget11 {h p q d i j : ℕ} (hs : Schedule h p q d) (hi : i < h/125+3)
    (hl : h ≤ j) (hu : j ≤ h+1) :
    1000000*(d-i)+161*h+j*1000000 ≤
      (q-i)*1923000 + (p-q)*1257000 + j*553000 := by
  obtain ⟨u,hw⟩ := hs
  by_cases hc : h < 125
  · have h₁ : h/125 = 0 := Nat.div_eq_of_lt hc
    have h₂ : h/200 = 0 := Nat.div_eq_of_lt (by omega)
    rw [h₁] at hi
    rw [h₂] at hw
    rcases hw with hw|hw|hw <;> omega
  rcases hw with hw|hw|hw <;> omega

theorem budget12 {h p q d i j : ℕ} (hs : Schedule h p q d) (hi : i < h/125+3)
    (hl : h ≤ j) (hu : j ≤ h+1) :
    1000000*(d-i)+161*h+j*1000000 ≤
      (q-i)*1225000 + (p-q)*0 + j*1257000 := by
  obtain ⟨u,hw⟩ := hs
  by_cases hc : h < 125
  · have h₁ : h/125 = 0 := Nat.div_eq_of_lt hc
    have h₂ : h/200 = 0 := Nat.div_eq_of_lt (by omega)
    rw [h₁] at hi
    rw [h₂] at hw
    rcases hw with hw|hw|hw <;> omega
  rcases hw with hw|hw|hw <;> omega

theorem budget13 {h p q d i j : ℕ} (hs : Schedule h p q d) (hi : i < h/125+3)
    (hl : h ≤ j) (hu : j ≤ h+1) :
    1000000*(d-i)+161*h+j*1000000 ≤
      (q-i)*1992000 + (p-q)*590000 + j*599000 := by
  obtain ⟨u,hw⟩ := hs
  by_cases hc : h < 125
  · have h₁ : h/125 = 0 := Nat.div_eq_of_lt hc
    have h₂ : h/200 = 0 := Nat.div_eq_of_lt (by omega)
    rw [h₁] at hi
    rw [h₂] at hw
    rcases hw with hw|hw|hw <;> omega
  rcases hw with hw|hw|hw <;> omega

theorem budget14 {h p q d i j : ℕ} (hs : Schedule h p q d) (hi : i < h/125+3)
    (hl : h ≤ j) (hu : j ≤ h+1) :
    1000000*(d-i)+161*h+j*1000000 ≤
      (q-i)*1887000 + (p-q)*599000 + j*590000 := by
  obtain ⟨u,hw⟩ := hs
  by_cases hc : h < 125
  · have h₁ : h/125 = 0 := Nat.div_eq_of_lt hc
    have h₂ : h/200 = 0 := Nat.div_eq_of_lt (by omega)
    rw [h₁] at hi
    rw [h₂] at hw
    rcases hw with hw|hw|hw <;> omega
  rcases hw with hw|hw|hw <;> omega

theorem budget15 {h p q d i j : ℕ} (hs : Schedule h p q d) (hi : i < h/125+3)
    (hl : h ≤ j) (hu : j ≤ h+1) :
    1000000*(d-i)+161*h+j*1000000 ≤
      (q-i)*2726000 + (p-q)*1257000 + j*0 := by
  obtain ⟨u,hw⟩ := hs
  by_cases hc : h < 125
  · have h₁ : h/125 = 0 := Nat.div_eq_of_lt hc
    have h₂ : h/200 = 0 := Nat.div_eq_of_lt (by omega)
    rw [h₁] at hi
    rw [h₂] at hw
    rcases hw with hw|hw|hw <;> omega
  rcases hw with hw|hw|hw <;> omega

end Three
end Erdos699.Peaks.Eight.ShortSpan
