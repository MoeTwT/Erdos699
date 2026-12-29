module

public import Erdos699.EightJetIntegralPair
public import Erdos699.EightTopEscape

/-! # A nonvanishing integral interpolant from two modular witnesses -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.TopPair
open Finset JetCover MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1100000000

variable {ι : Type} [Fintype ι] {p k n j : ℕ} [Fact p.Prime]

def highest (k : ℕ) (f : Plane (ZMod p)) (i : Fin (k+1)) : ZMod p :=
  f.coeff (expPair (k-i.val) i.val)

private theorem mapped {F : Biv} {f : Plane (ZMod p)}
    (h : MvPolynomial.map (Int.castRingHom (ZMod p)) F = f)
    (i : Fin (k+1)) : (F.coeff (expPair (k-i.val) i.val) : ZMod p) = highest k f i := by
  rw [highest, ← h, coeff_map]
  rfl

theorem exists_nonzero (hp : p ≤ 2^20) (hk : 0 < k) (hu : k ≤ 100)
    (hj : j ≤ n) (hn : 2^1100000000 ≤ n)
    (a : ι → Fin 2 → ℕ) (m : ι → ℕ) (ha : ∀ i z, a i z ≤ 7)
    (hs : Interpolates (fun i z => (a i z : ZMod p)) m (k+1))
    {f g : Plane (ZMod p)} (hf : f ∈ space (ZMod p) (k+1))
    (hm : ∀ i, f ∈ pointIdeal (fun z => (a i z : ZMod p)) ^ m i)
    (hg : g ∈ space (ZMod p) (k+1))
    (hm' : ∀ i, g ∈ pointIdeal (fun z => (a i z : ZMod p)) ^ m i)
    (hpair : PrimePair (highest k f) (highest k g)) :
    ∃ F : Biv, F.totalDegree ≤ k ∧ (∀ e, (F.coeff e).natAbs ≤ 2^2000000) ∧
      eval ![(n:ℤ),(j:ℤ)] F ≠ 0 ∧ ∀ i, ∀ e : Exp2, e 0 + e 1 < m i →
        (shiftAt (fun z => (a i z : ℤ)) F).coeff e = 0 := by
  obtain ⟨F,df,bf,ef,jf⟩ := JetLift.lift hp hu a m ha hs hf hm
  obtain ⟨G,dg,bg,eg,jg⟩ := JetLift.lift hp hu a m ha hs hg hm'
  by_cases zf : eval ![(n:ℤ),(j:ℤ)] F = 0
  · exact ⟨G,dg,bg,no_common hk (hu.trans (by decide)) hj hn df dg bf bg
      (mapped ef) (mapped eg) hpair zf,jg⟩
  exact ⟨F,df,bf,zf,jf⟩

end Erdos699.Peaks.Eight.Quint.TopPair
