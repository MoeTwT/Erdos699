module

public import Erdos699.EightExtendedLimit
public import Erdos699.EightHighData

/-! # Arithmetic constraints on four sections in degrees 21 through 27 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Extended
open Finset MvPolynomial Slots Solo ShortSpan Residual Quartic025 Nine Nine.Combine ProductTree PeakBoundary
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2000000000

structure Data (d : ℕ) (x m : Quad) : Prop where
  ca : Limit d 5 m.a x.a
  cb : Limit d 1 m.b x.b
  cc : Limit d 0 m.c x.c
  cd : Limit d 2 m.d x.d
  hv : ProductTree.Valid fullTable x
  hx : x.LE ⟨800899,820199,833899,844599⟩

variable {d : ℕ} {x m : Quad}

theorem Data.exclude (h : Data d x m) (i : ℕ) (u : Quad)
    (hi : (fetch fullTable i).C ≤ (fetch fullTable i).value u) (hu : u.LE x) : False := by
  have hl : (fetch fullTable i).value u ≤ (fetch fullTable i).value x := by
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (min_le_min (Nat.mul_le_mul_left _ hu.1) le_rfl)
      (min_le_min (Nat.mul_le_mul_left _ hu.2.1) le_rfl))
      (min_le_min (Nat.mul_le_mul_left _ hu.2.2.1) le_rfl))
      (min_le_min (Nat.mul_le_mul_left _ hu.2.2.2) le_rfl)
  exact Nat.not_lt_of_ge (hi.trans hl) (valid_fetch h.hv i)

def probe (d t r M L : ℕ) (v : ℕ × ℕ × ℕ) : Bool :=
  let (K,b,e) := v
  decide (28 ≤ K ∧ K ≤ 2000 ∧ d ≤ b ∧ b ≤ 1000 ∧
    4125*((r+1)*(K*(K+1)/2)) + 40000000*(K*M) <
      40000000*((b+1)*(b+2)/2 - (b-d+1)*(b-d+2)/2) ∧
    70000+b*1000000 ≤ e*K ∧ L+2+e+1997*(t-r) ≤ 1000000)

theorem Limit.lower {t S ℓ : ℕ} (h : Limit d t S ℓ) (M L : ℕ) (v : List (ℕ × ℕ × ℕ))
    (hprobe : ∀ r ∈ Finset.range (t+1), probe d t r M L (v.getD r (0,0,0)) = true)
    (hs : S ≤ M) : L ≤ ℓ := by
  obtain ⟨r,hr,h⟩ := h
  specialize hprobe r hr
  generalize v.getD r (0,0,0) = z at hprobe
  obtain ⟨K,b,e⟩ := z
  unfold probe at hprobe
  dsimp only at hprobe
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := of_decide_eq_true hprobe
  have he := h K b e h1 h2 h3 h4
    (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left K hs)) _) h5) h6
  omega

variable {n j : ℕ} {F : Biv} {μ : GridPt → ℕ}
    (c : Equation n j 4100 F μ) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
include c hij hj hbad

theorem limits5102 (h : residues n 3 = ⟨5,1,0,2⟩) :
    Data F.totalDegree (levels n) (occupiedOrders (restrictOrder n j μ)) := by
  have hr : Three.placement (residues n 3) := Or.inr (Or.inl h)
  have hw := (slot_pack hij hj hbad).trans h
  have ht := slot_lt n
  have hd := slot_dvd n
  have hs : (Quad.pack (slot n)).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad hs (hd 2) (hd 3) (hd 5) (hd 7)
  have hn := PeakBoundary.triple_large hij hj hbad hr
  have hl := CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl h))
  have h1 := Ord5102.main_exact hij hj hbad ht hd hw
  have h2 := Ord5102.trim_exact hij hj hbad ht hd hw
  exact ⟨occupied_limit c hij hj hbad hl hr (p:=2) (t:=5) (by decide) (congrArg Quad.a hw),
    occupied_limit c hij hj hbad hl hr (p:=3) (t:=1) (by decide) (congrArg Quad.b hw),
    occupied_limit c hij hj hbad hl hr (p:=5) (t:=0) (by decide) (congrArg Quad.c hw),
    occupied_limit c hij hj hbad hl hr (p:=7) (t:=2) (by decide) (congrArg Quad.d hw),
    full_valid hin hn,
    (range5102 hin hn ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩ h1 h2).2.1⟩

end Erdos699.Peaks.Eight.Quint.Geo.High.Extended
