module

public import Erdos699.EightHighUpper
public import Erdos699.EightHighCaps14
public import Erdos699.EightHighCaps15
public import Erdos699.EightHighCaps16
public import Erdos699.EightHighCaps17
public import Erdos699.EightHighCaps18
public import Erdos699.EightHighCaps19
public import Erdos699.EightHighCaps20

/-!
# A uniform restriction on equations through a candidate of placement 5102

Restrict the orders to the strong marks and set them to zero elsewhere.
Each free row is still saturated. The four other row sums dominate a
listed pattern. The number of strong marks need not be prescribed.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open MvPolynomial Finset ShortSpan Nine

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1000000000

theorem Data.orders {d : ℕ} {x m : Quad} (h : Data d x m)
    (hlo : 14 ≤ d) (hhi : d ≤ 20) : HighOrders d m := by
  have hd : d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 := by omega
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.degree14
  · exact h.degree15
  · exact h.degree16
  · exact h.degree17
  · exact h.degree18
  · exact h.degree19
  · exact h.degree20

theorem necessary {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
    {G : Biv} (hg : G ≠ 0) (hd : G.totalDegree ≤ 20)
    (hb : ∀ e, (G.coeff e).natAbs ≤ 2^3840) (hz : eval ![(n:ℤ),(j:ℤ)] G = 0) :
    ∃ (F : Biv) (μ : GridPt → ℕ), Prime F ∧ 14 ≤ F.totalDegree ∧
      F.totalDegree ≤ G.totalDegree ∧ eval ![(n:ℤ),(j:ℤ)] F = 0 ∧
      (∀ p, p ∉ points n j → μ p = 0) ∧
      (∀ p, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0) ∧
      FullRows (sectionOrder μ) F.totalDegree ∧ HighOrders F.totalDegree (occupiedOrders μ) := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  obtain ⟨F,μ,c,hF⟩ := of_root hij hj hbad hp hg hd hb hz
  have hl := fourteen hij hj hbad hr c
  exact ⟨F,restrictOrder n j μ,c.prime,hl,hF,c.root,
    fun p h => by simp only [restrictOrder,ite_eq_right h],
    restricted c,free_rows hij hj hbad hp c,
    (limits5102 c hij hj hbad hr).orders hl c.hi⟩

end Erdos699.Peaks.Eight.Quint.Geo.High
