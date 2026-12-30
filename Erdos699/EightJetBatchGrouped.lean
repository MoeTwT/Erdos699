module

public import Erdos699.EightJetBatchCache

/-! # Sharing the first packed multiplication across sites in the same column -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Batch
open Finset MvPolynomial Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 2200000

def grouped (p n r d i : ℕ) (W : Lookup) (S : Sites) (m : Table) : Bool :=
  (fits d m && admissible p n m) &&
  (decide (n*p < 2^32 ∧ d+1 < n ∧ i ≤ d+1) &&
  ((S.all fun z => decide (z.1 < 8 ∧ z.2.1 < 8 ∧ z.2.2 ≤ r)) &&
  let M := m.map block
  (List.range 8).all fun b =>
    let col := S.filter fun z => z.2.1 == b
    (List.range r).all fun v =>
      let B := W b v
      let t := stage p n M B
      col.all fun z =>
        (List.range (z.2.2-v)).all fun u =>
          let A := W z.1 u
          dot p n t A == entry n (d+1-i) A * entry n i B % p))

theorem grouped_witness {p n r d i : ℕ} [Fact p.Prime] {S : Sites} {W : Lookup}
    (hv : validate p n r W = true) (m : Table)
    (h : grouped p n r d i W S m = true) :
    X 0 ^ (d+1-i) * X 1 ^ i ∈
      represented (fun j z => (coords S j z : ZMod p)) (orders S) d := by
  apply fast_witness hv m
  simp only [grouped,fast,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,
    List.mem_filter,beq_iff_eq] at h ⊢
  obtain ⟨ha,hp,hg,hc⟩ := h
  refine ⟨ha,hp,?_⟩
  intro z hz
  have hs := hg _ hz
  refine ⟨hs,?_⟩
  intro v hv' u hu
  exact hc _ hs.2.1 v (hv'.trans_le hs.2.2) z ⟨hz,rfl⟩ u hu

end Erdos699.JetCover.LineReduction.Batch
