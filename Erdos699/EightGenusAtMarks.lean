module

public import Erdos699.EightGenusTwentyFive
public import Erdos699.EightHighSixteen
public import Erdos699.EightGeoDecic

/-! # How the genus inequality restricts the four occupied rows -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open MvPolynomial Finset ShortSpan Nine Solo
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem occupied_upper {F : Biv} {μ : GridPt → ℕ} (c : Equation n j 4100 F μ)
    (hc : strongCount n j ≤ 25) :
    (occupiedOrders (restrictOrder n j μ)).sum ≤ F.totalDegree + 5 := by
  have hn : (n,j) ∉ points n j := fun h =>
    (not_lt_of_ge (hij.le.trans (hj.trans (Nat.div_le_self _ _)))) (mem_points.mp h).1
  have he := total_order_25 (μ:=μ) c.prime
    ((by decide : 15 ≤ 16).trans (sixteen hij hj hbad hr c))
    ((points_card n j).le.trans hc) hn c.root (fun p _ => c.lower p)
  have hh : (∑ p ∈ points n j, μ p) =
      ∑ t ∈ range 8, sectionOrder (restrictOrder n j μ) t := by
    rw [points_sum]
    apply sum_congr rfl
    intro t ht
    rw [masked (μ:=μ) (mem_range.mp ht) hij hj hbad,rowPoints_sum]
  have hf := free_rows hij hj hbad (Or.inr (Or.inl hr)) c
  rw [hh,show range 8 = ({3,4,6,7} : Finset ℕ) ∪ {0,1,2,5} by decide,
    sum_union (by decide),sum_congr rfl hf] at he
  simp only [sum_insert (by decide : (3:ℕ) ∉ ({4,6,7} : Finset ℕ)),
    sum_insert (by decide : (4:ℕ) ∉ ({6,7} : Finset ℕ)),
    sum_insert (by decide : (6:ℕ) ∉ ({7} : Finset ℕ)),sum_singleton,
    sum_insert (by decide : (0:ℕ) ∉ ({1,2,5} : Finset ℕ)),
    sum_insert (by decide : (1:ℕ) ∉ ({2,5} : Finset ℕ)),
    sum_insert (by decide : (2:ℕ) ∉ ({5} : Finset ℕ))] at he
  simp only [Quad.sum,occupiedOrders]
  omega

theorem necessary_at_25 (hc : strongCount n j = 25)
    {G : Biv} (hg : G ≠ 0) (hd : G.totalDegree ≤ 20)
    (hb : ∀ e, (G.coeff e).natAbs ≤ 2^3840) (hz : eval ![(n:ℤ),(j:ℤ)] G = 0) :
    ∃ (F : Biv) (μ : GridPt → ℕ), Prime F ∧ 16 ≤ F.totalDegree ∧
      F.totalDegree ≤ G.totalDegree ∧ eval ![(n:ℤ),(j:ℤ)] F = 0 ∧
      (∀ p, 0 < μ p ↔ p ∈ points n j) ∧
      (∀ p, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0) ∧
      FullRows (sectionOrder μ) F.totalDegree ∧ HighOrders F.totalDegree (occupiedOrders μ) ∧
      (occupiedOrders μ).sum ≤ F.totalDegree + 5 := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  obtain ⟨F,μ,c,hF⟩ := of_root hij hj hbad hp hg hd hb hz
  have hl := sixteen hij hj hbad hr c
  exact ⟨F,restrictOrder n j μ,c.prime,hl,hF,c.root,support_exact c hij hj hbad,
    restricted c,free_rows hij hj hbad hp c,
    (limits5102 c hij hj hbad hr).orders ((by decide : 14 ≤ 16).trans hl) c.hi,
    occupied_upper hij hj hbad hr c hc.le⟩

end Erdos699.Peaks.Eight.Quint.Geo.High
