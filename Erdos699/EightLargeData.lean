module

public import Erdos699.EightHighData

/-! # Row inequalities at the larger elimination height -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Finset Nine
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000000000

/-- The row has r strong marks. Every remaining position costs at most 1997. -/
def LargeLimit (d t S ℓ : ℕ) : Prop :=
  ∃ r ∈ range (t+1), ∀ K b e : ℕ, 21 ≤ K → K ≤ 2000 → d ≤ b → b ≤ 1000 →
    4125*((r+1)*(K*(K+1)/2)) + 54000000*(K*S) <
      54000000*((b+1)*(b+2)/2 - (b-d+1)*(b-d+2)/2) →
    70000+b*1000000 ≤ e*K → 1000000 ≤ ℓ+2+e+1997*(t-r)

structure LargeData (d : ℕ) (x m : Quad) : Prop where
  base : Data d x m
  ca : LargeLimit d 5 m.a x.a
  cb : LargeLimit d 1 m.b x.b
  cc : LargeLimit d 0 m.c x.c
  cd : LargeLimit d 2 m.d x.d

variable {d : ℕ}

def largeProbe (d t r M L : ℕ) (v : ℕ × ℕ × ℕ) : Bool :=
  let (K,b,e) := v
  decide (21 ≤ K ∧ K ≤ 2000 ∧ d ≤ b ∧ b ≤ 1000 ∧
    4125*((r+1)*(K*(K+1)/2)) + 54000000*(K*M) <
      54000000*((b+1)*(b+2)/2 - (b-d+1)*(b-d+2)/2) ∧
    70000+b*1000000 ≤ e*K ∧ L+2+e+1997*(t-r) ≤ 1000000)

theorem LargeLimit.lower {t S ℓ : ℕ} (h : LargeLimit d t S ℓ) (M L : ℕ) (v : List (ℕ × ℕ × ℕ))
    (hlargeProbe : ∀ r ∈ Finset.range (t+1), largeProbe d t r M L (v.getD r (0,0,0)) = true)
    (hs : S ≤ M) : L ≤ ℓ := by
  obtain ⟨r,hr,h⟩ := h
  specialize hlargeProbe r hr
  generalize v.getD r (0,0,0) = z at hlargeProbe
  obtain ⟨K,b,e⟩ := z
  unfold largeProbe at hlargeProbe
  dsimp only at hlargeProbe
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := of_decide_eq_true hlargeProbe
  have he := h K b e h1 h2 h3 h4
    (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left K hs)) _) h5) h6
  omega

end Erdos699.Peaks.Eight.Quint.Geo.High
