module

public import Erdos699.EightQuintRank
public import Erdos699.EightQuintFactorTwenty

/-!
# Uniqueness of the quintic at twenty strong marks

Even a quintic of arbitrary height through the same marks must be
proportional to the short prime polynomial. The statement uses
cross multiplication, so no choice of field normalization is required.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open Finset MvPolynomial ShortSpan Solo

set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {n j : ℕ}

def covers (n j : ℕ) (P : Biv) : Prop :=
  ∀ t : ℕ, t < 8 → ∀ s ∈ strongMarks n j t, eval ![(t:ℤ),(s:ℤ)] P = 0

theorem missing_zero (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    {F : Biv} (sf : Small F) (hF : covers n j F) {d : Exp2} (hf : F.coeff d ≠ 0)
    {G : Biv} (hg : G.totalDegree ≤ 5) (hG : covers n j G) (hc : G.coeff d = 0) :
    G = 0 := by
  by_contra hne
  let S := ((range 8).sigma (strongMarks n j)).image fun p => (p.1,p.2)
  have grid (p : ℕ × ℕ) (hp : p ∈ S) : p.1 < 8 ∧ p.2 < 8 ∧
      eval ![(p.1:ℤ),(p.2:ℤ)] G = 0 := by
    obtain ⟨⟨t,s⟩,hm,rfl⟩ := mem_image.mp hp
    obtain ⟨ht,hs⟩ := mem_sigma.mp hm
    have ht' := mem_range.mp ht
    exact ⟨ht',(Quartic025.mark_le hij hj hbad ht' (mem_filter.mp hs).1).trans_lt ht',hG t ht' s hs⟩
  have hd : d ∈ F.support := mem_support_iff.mpr hf
  obtain ⟨Q,hq,sq,hc',hz⟩ := shrink_missing S
    (fun p hp => ⟨(grid p hp).1,(grid p hp).2.1⟩) hne hg (support_le sf.1 hd) hc
    (fun p hp => (grid p hp).2.2)
  apply independent_obstruction hij hj hbad hr (support_nonempty.mp ⟨d,hd⟩)
    hq sf sq ⟨d,hf,hc'⟩ hF
  intro t ht s hs
  exact hz (t,s) (mem_image.mpr ⟨⟨t,s⟩,mem_sigma.mpr ⟨mem_range.mpr ht,hs⟩,rfl⟩)

theorem proportional (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    {F : Biv} (sf : Small F) (hF : covers n j F) {d : Exp2} (hf : F.coeff d ≠ 0)
    {G : Biv} (hg : G.totalDegree ≤ 5) (hG : covers n j G) :
    C (F.coeff d) * G = C (G.coeff d) * F := by
  apply sub_eq_zero.mp
  apply missing_zero hij hj hbad hr sf hF hf
  · refine (totalDegree_sub ..).trans (max_le ?_ ?_)
    · exact (totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add]; exact hg)
    · exact (totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add]; exact sf.1)
  · intro t ht s hs
    rw [map_sub,map_mul,map_mul,hG t ht s hs,hF t ht s hs,mul_zero,mul_zero,sub_zero]
  rw [AddMonoidAlgebra.coeff_sub,sub_apply,coeff_C_mul,coeff_C_mul,mul_comm,sub_self]

theorem unique_twenty (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (he : strongCount n j = 20) :
    ∃ F : Biv, Prime F ∧ F.totalDegree = 5 ∧ Small F ∧ covers n j F ∧
      eval ![(n:ℤ),(j:ℤ)] F = 0 ∧ ∃ d : Exp2, F.coeff d ≠ 0 ∧
        ∀ G : Biv, G.totalDegree ≤ 5 → covers n j G →
          C (F.coeff d) * G = C (G.coeff d) * F := by
  obtain ⟨F,hf,ht,sf,hF,h0⟩ := twenty_prime hij hj hbad hr he
  obtain ⟨d,hd⟩ := support_nonempty.mpr hf.ne_zero
  have hn := mem_support_iff.mp hd
  exact ⟨F,hf,ht,sf,hF,h0,d,hn,fun _ hg hG => proportional hij hj hbad hr sf hF hn hg hG⟩

end Erdos699.Peaks.Eight.Quint
