module

public import Erdos699.EightExtendedData

/-!
# More than half of the degree on sections zero and one

Six inequalities cap the sum of the levels at 3 and 5. If the orders
sum to at most half the degree, contact of order 1800 on each section
gives the opposite bound. Only the degree and dimension parameters of
the auxiliary curves enter the finite calculation.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Extended
open Finset Nine Nine.Combine ProductTree PeakBoundary
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 60000

variable {d : ℕ} {x m : Quad}

private theorem price_pair (h : Data d x m) : x.b + x.c < 1467000 := by
  have hb : x.b ≤ 820199 := h.hx.2.1
  have hc : x.c ≤ 833899 := h.hx.2.2.1
  have h617 : min x.b 631305 + min x.c 832762 < 1459778 := by
    have he := h.hv ⟨⟨0,1,1,0⟩,⟨0,631305,832762,0⟩,1459778⟩
      (List.mem_iff_getElem.mpr ⟨617,by decide +kernel,by rfl⟩)
    simpa [Row.holds, Row.value] using he
  have h42 : min x.b 638011 + min x.c 818948 < 1454880 := by
    have he := h.hv ⟨⟨0,1,1,0⟩,⟨0,638011,818948,0⟩,1454880⟩
      (List.mem_iff_getElem.mpr ⟨42,by decide +kernel,by rfl⟩)
    simpa [Row.holds, Row.value] using he
  have h47 : min x.b 651839 + min x.c 779532 < 1428308 := by
    have he := h.hv ⟨⟨0,1,1,0⟩,⟨0,651839,779532,0⟩,1428308⟩
      (List.mem_iff_getElem.mpr ⟨47,by decide +kernel,by rfl⟩)
    simpa [Row.holds, Row.value] using he
  have h691 : min x.b 701721 + min x.c 748973 < 1438082 := by
    have he := h.hv ⟨⟨0,1,1,0⟩,⟨0,701721,748973,0⟩,1438082⟩
      (List.mem_iff_getElem.mpr ⟨691,by decide +kernel,by rfl⟩)
    simpa [Row.holds, Row.value] using he
  have h41 : min x.b 734330 + min x.c 694910 < 1424184 := by
    have he := h.hv ⟨⟨0,1,1,0⟩,⟨0,734330,694910,0⟩,1424184⟩
      (List.mem_iff_getElem.mpr ⟨41,by decide +kernel,by rfl⟩)
    simpa [Row.holds, Row.value] using he
  have h669 : min x.b 751192 + min x.c 628844 < 1377008 := by
    have he := h.hv ⟨⟨0,1,1,0⟩,⟨0,751192,628844,0⟩,1377008⟩
      (List.mem_iff_getElem.mpr ⟨669,by decide +kernel,by rfl⟩)
    simpa [Row.holds, Row.value] using he
  omega

private def size (d s : ℕ) := 1800*s/d+27
private def rate (d s : ℕ) := 1000000*s/d+15050

private def feasible (d s : ℕ) : Bool :=
  let b := size d s
  decide (d ≤ b ∧ b ≤ 1000 ∧
    4125*(2*(1800*1801/2)) + 40000000*(1800*s) <
      40000000*((b+1)*(b+2)/2 - (b-d+1)*(b-d+2)/2) ∧
    70000+b*1000000 ≤ rate d s*1800)

private theorem estimate {s t x : ℕ} (h : Limit d t s x)
    (hl : 21 ≤ d) (hu : d ≤ 27) (ht : t ≤ 1) (hs : 2*s ≤ d) :
    1000000 ≤ x + 2 + rate d s + 1997*t := by
  have hc : feasible d s = true :=
    (by decide +kernel : ∀ a ∈ range 28, 21 ≤ a → ∀ i ∈ range 14, 2*i ≤ a → feasible a i = true)
      d (mem_range.mpr (by omega)) hl s (mem_range.mpr (by omega)) hs
  unfold feasible at hc
  dsimp only at hc
  obtain ⟨h₁,h₂,h₃,h₄⟩ := of_decide_eq_true hc
  obtain ⟨r,hr,h⟩ := h
  have h2 : r+1 ≤ 2 := by simp at hr; omega
  have he := h 1800 (size d s) (rate d s) (by decide) (by decide) h₁ h₂
    (lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)) le_rfl) h₃) h₄
  omega

theorem Data.half (h : Data d x m) (hl : 21 ≤ d) (hu : d ≤ 27) :
    d < 2*(m.c+m.b) := by
  by_contra! he
  have hb := estimate h.cb hl hu le_rfl (by omega)
  have hc := estimate h.cc hl hu (by decide) (by omega)
  have hp := price_pair h
  have hr : rate d m.c + rate d m.b ≤ 530100 := by
    unfold rate
    have h1 : 1000000*m.c/d + 1000000*m.b/d ≤ (1000000*m.c+1000000*m.b)/d :=
      Nat.div_add_div_le_add_div
    rw [← Nat.mul_add] at h1
    have h2 : 1000000*(m.c+m.b)/d ≤ 500000 := by
      exact (Nat.div_le_div_right (show 1000000*(m.c+m.b) ≤ 500000*d by omega)).trans
        (Nat.mul_div_cancel _ (by omega : 0 < d)).le
    omega
  omega

end Erdos699.Peaks.Eight.Quint.Geo.High.Extended
