module

public import Erdos699.EightHighLimit
public import Erdos699.EightPeakRange5102

/-!
# Contact bounds combined with simultaneous upper estimates for 5102

The section orders are listed in the order 5, 1, 0, 2 matching the
coordinates for the primes 2, 3, 5, 7 in the level vector.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Nine Nine.Combine ProductTree PeakBoundary

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 1000000000

structure Data (d : ℕ) (x m : Quad) : Prop where
  ca : Limit d 5 m.a x.a
  cb : Limit d 1 m.b x.b
  cc : Limit d 0 m.c x.c
  cd : Limit d 2 m.d x.d
  cut₁ : 33*m.a + 77*m.b + 91*m.c + 58*m.d ≤ 76*d
  cut₂ : 55*m.a + 116*m.b + 110*m.c + 101*m.d ≤ 116*d
  h1 : 182999683 ≤ Quad.dot ⟨33,77,91,58⟩ x
  h2 : 265999545 ≤ Quad.dot ⟨55,116,110,101⟩ x
  hv : ProductTree.Valid fullTable x
  hx : x.LE ⟨800899,820199,833899,844599⟩

theorem dataOf {n d : ℕ} {w m : Quad}
    (hin : JointSlots.Input n w) (hn : 2^500000000 ≤ n)
    (h1 : 182999683 ≤ Quad.dot ⟨33,77,91,58⟩ (levels n))
    (h2 : 265999545 ≤ Quad.dot ⟨55,116,110,101⟩ (levels n))
    (ca : Limit d 5 m.a (levels n).a)
    (cb : Limit d 1 m.b (levels n).b)
    (cc : Limit d 0 m.c (levels n).c)
    (cd : Limit d 2 m.d (levels n).d)
    (cut₁ : 33*m.a + 77*m.b + 91*m.c + 58*m.d ≤ 76*d)
    (cut₂ : 55*m.a + 116*m.b + 110*m.c + 101*m.d ≤ 116*d) :
    Data d (levels n) m :=
  ⟨ca,cb,cc,cd,cut₁,cut₂,h1,h2,full_valid hin hn,
    (range5102 hin hn ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩ h1 h2).2.1⟩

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
  decide (21 ≤ K ∧ K ≤ 2000 ∧ d ≤ b ∧ b ≤ 1000 ∧
    4125*((r+1)*(K*(K+1)/2)) + 24000000*(K*M) <
      24000000*((b+1)*(b+2)/2 - (b-d+1)*(b-d+2)/2) ∧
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

open Finset MvPolynomial Slots Solo ShortSpan Residual Quartic025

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
  have hf := free_rows hij hj hbad hr c
  have hpos := (by decide : 0 < 9).trans_le c.lo
  exact dataOf hin (PeakBoundary.triple_large hij hj hbad hr)
    (Ord5102.main_exact hij hj hbad ht hd hw)
    (Ord5102.trim_exact hij hj hbad ht hd hw)
    (occupied_limit c hij hj hbad hr (p:=2) (t:=5) (by decide) (congrArg Quad.a hw))
    (occupied_limit c hij hj hbad hr (p:=3) (t:=1) (by decide) (congrArg Quad.b hw))
    (occupied_limit c hij hj hbad hr (p:=5) (t:=0) (by decide) (congrArg Quad.c hw))
    (occupied_limit c hij hj hbad hr (p:=7) (t:=2) (by decide) (congrArg Quad.d hw))
    (cut87 c.prime hpos c.root (restricted c) hf (signed87_full hij hj (large hij hj hbad)))
    (cut118 c.prime hpos c.root (restricted c) hf (signed118_full hij hj))

end Erdos699.Peaks.Eight.Quint.Geo.High
