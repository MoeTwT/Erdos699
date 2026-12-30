module

public import Erdos699.EightJetBatchLine

/-! # Grouped coefficients for a general line restriction or a kernel vector -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Batch
open Finset MvPolynomial Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 2300000

def columns (p n r : ℕ) (W : Lookup) (S : Sites) (m : Table)
    (goal : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Bool :=
  admissible p n m &&
  ((S.all fun z => decide (z.1 < 8 ∧ z.2.1 < 8 ∧ z.2.2 ≤ r)) &&
  let M := m.map block
  (List.range 8).all fun b =>
    let col := S.filter fun z => z.2.1 == b
    (List.range r).all fun v =>
      let t := stage p n M (W b v)
      col.all fun z =>
        (List.range (z.2.2-v)).all fun u =>
          dot p n t (W z.1 u) == goal z.1 b z.2.2 u v)

variable {p n r d i q : ℕ} [Fact p.Prime] {S : Sites} {W : Lookup}
  {m : Table} {ls : List ℕ}

omit [Fact p.Prime] in
theorem columns_spec {goal : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (h : columns p n r W S m goal = true) : verify p n r W S m goal = true := by
  simp only [columns,verify,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    decide_eq_true_eq,List.mem_filter,beq_iff_eq] at h ⊢
  obtain ⟨ha,hg,hc⟩ := h
  refine ⟨ha,?_⟩
  intro z hz
  have hs := hg _ hz
  refine ⟨hs,?_⟩
  intro v hv u hu
  exact hc _ hs.2.1 v (hv.trans_le hs.2.2) z ⟨hz,rfl⟩ u hu

theorem columns_line (hv : validate p n r W = true) (m : Table)
    (h : (fits d m && columns p n r W S m (digitValue p (witnessEval p ls i q []))) = true) :
    expr p ls i q ∈ represented (fun j z => (coords S j z : ZMod p)) (orders S) d := by
  obtain ⟨hd,hc⟩ := Bool.and_eq_true_iff.mp h
  exact fast_line hv m (Bool.and_eq_true_iff.mpr ⟨hd,columns_spec hc⟩)

theorem columns_table (hv : validate p n r W = true) (m : Table)
    (h : columns p n r W S m (fun _ _ _ _ _ => 0) = true) (j : Fin S.length) :
    polyTable p m ∈ pointIdeal (fun i => (coords S j i : ZMod p)) ^ orders S j :=
  fast_table hv m (columns_spec h) j

end Erdos699.JetCover.LineReduction.Batch
