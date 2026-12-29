module

public import Erdos699.EightVariableEstimate
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Passing from marked sections to all local orders of the prime curve -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025 Conic025 ExtendedContact
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 2000000000

theorem larger_total {d t s z x : ℕ} (h : Extended.Limit d t s x) (hz : s ≤ z) :
    Extended.Limit d t z x := by
  obtain ⟨r,hr,h⟩ := h
  refine ⟨r,hr,fun K b e hk hu hb hv hg he => h K b e hk hu hb hv ?_ he⟩
  exact lt_of_le_of_lt (Nat.add_le_add le_rfl
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hz))) hg

variable {n j : ℕ} {F : Biv} {μ : GridPt → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (c : Extended.Equation n j 4100 F μ)
include hij hj hbad hr c

theorem raw_data : Extended.Data F.totalDegree (levels n) (occupiedOrders μ) := by
  have hm (t : ℕ) : sectionOrder (restrictOrder n j μ) t ≤ sectionOrder μ t := by
    apply sum_le_sum
    intro s _
    unfold restrictOrder
    split <;> omega
  have h := Extended.limits5102 c hij hj hbad hr
  exact ⟨larger_total h.ca (hm 5),larger_total h.cb (hm 1),larger_total h.cc (hm 0),
    larger_total h.cd (hm 2),h.hv,h.hx⟩

theorem raw_full (lo : 10 ≤ F.totalDegree) : FullRows (sectionOrder μ) F.totalDegree := by
  obtain ⟨ν,hν,hs,_⟩ := free_twentyseven hij hj hbad hr c.prime lo c.hi c.height c.root
  intro t ht
  refine (raw_section c t).antisymm ((hs t ht).ge.trans ?_)
  refine sum_le_sum fun s _ => ?_
  obtain ⟨e,he,hle⟩ := c.upper (t,s)
  exact (le_of_not_gt fun h => (mem_support_iff.mp he) (hν (t,s) e h)).trans hle

theorem raw_cuts (lo : 10 ≤ F.totalDegree) :
    let m := occupiedOrders μ
    33*m.a + 77*m.b + 91*m.c + 58*m.d ≤ 76*F.totalDegree ∧
      55*m.a + 116*m.b + 110*m.c + 101*m.d ≤ 116*F.totalDegree := by
  have hf := raw_full hij hj hbad hr c lo
  have hp : 0 < F.totalDegree := by omega
  exact ⟨cut87 c.prime hp c.root c.lower hf (signed87_full hij hj (large hij hj hbad)),
    cut118 c.prime hp c.root c.lower hf (signed118_full hij hj)⟩

end Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
