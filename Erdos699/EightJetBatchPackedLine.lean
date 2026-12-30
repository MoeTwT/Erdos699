module

public import Erdos699.EightJetBatchRows
public import Erdos699.EightJetBatchColumns

/-! # Verifying line restrictions directly with packed coefficient rows -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Batch
open Finset MvPolynomial Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 2100000

def packedTests (p n r d : ℕ) (W : Lookup) (S : Sites) (M : List ℕ)
    (goal : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Bool :=
  validRows p n d M &&
  ((S.all fun z => decide (z.1 < 8 ∧ z.2.1 < 8 ∧ z.2.2 ≤ r)) &&
  (List.range 8).all fun b =>
    let col := S.filter fun z => z.2.1 == b
    (List.range r).all fun v =>
      let t := stage p n M (W b v)
      col.all fun z =>
        (List.range (z.2.2-v)).all fun u =>
          dot p n t (W z.1 u) == goal z.1 b z.2.2 u v)

theorem packedTests_spec {p n r d : ℕ} {S : Sites} {W : Lookup} {M : List ℕ}
    {goal : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (h : packedTests p n r d W S M goal = true) :
    (fits d (decode d M) && columns p n r W S (decode d M) goal) = true := by
  obtain ⟨hs,hh⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hd,hm⟩ := validRows_sound hs
  obtain ⟨hf,ha⟩ := Bool.and_eq_true_iff.mp hd
  unfold columns
  rw [hm]
  exact Bool.and_eq_true_iff.mpr ⟨hf,Bool.and_eq_true_iff.mpr ⟨ha,hh⟩⟩

theorem packed_line {p n r d i q : ℕ} [Fact p.Prime] {S : Sites} {W : Lookup} {ls : List ℕ}
    (hv : validate p n r W = true) (M : List ℕ)
    (h : packedTests p n r d W S M (digitValue p (witnessEval p ls i q [])) = true) :
    expr p ls i q ∈ represented (fun j z => (coords S j z : ZMod p)) (orders S) d :=
  columns_line hv (decode d M) (packedTests_spec h)

end Erdos699.JetCover.LineReduction.Batch
