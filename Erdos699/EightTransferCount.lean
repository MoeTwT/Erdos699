module

public import Erdos699.EightTransferGap
public import Erdos699.EightProfileCount5854
public import Erdos699.LayerPotential
public import Erdos699.EightTransferCells
import Erdos699.EightTriple
import Erdos699.EightAPBridge

/-!
# Transferring orders across the staggered cover

Only the first and last rows in a chain are used for the upper
bound on its span. The intervening growth estimates allow the
offsets and the second index to vary freely.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Transfer
open Finset Slots Nine ProfileCover ProfileSpeed ProfileSpeed.Refined

set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

theorem floor_spec {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    let L := floorAt (pairedProfile (levels n))
    (⟨L,L,L,L⟩ : Quad).LE (levels n) := by
  have hn14 : 14 ≤ n := by omega
  have htr := triples_sharp (large hij hj hbad) hn14
  have heq {p : ℕ} (h : p ∈ indices 8) : low 8 1000000 n p = low 9 1000000 n p := by
    obtain ⟨t,ht,hd⟩ := locate (by decide : 1 ≤ 8) n p
    unfold low levelAt top
    rw [ninth_eq hij hj hbad h ht hd]
  dsimp only at htr
  rw [heq (p:=2) (by decide), heq (p:=3) (by decide),
    heq (p:=5) (by decide), heq (p:=7) (by decide)] at htr
  have ha := htr.2.2.2
  have hb := htr.2.2.1
  have hc := Layers.triple237_of_failure hij hj hbad
  have hd := htr.1
  have hm := coord (paired_bounds hij hj hbad)
  have hs := growth_sum hij hj hbad
  clear * - ha hb hc hd hm hs
  simp only [floorAt, Quad.map, Quad.LE, lower, cap, Quad.sum, levels, Quad.pack] at *
  refine ⟨?_,?_,?_,?_⟩
  · refine (min_le_left _ _).trans ((min_le_left _ _).trans ?_)
    clear * - hs ha hm
    omega
  · refine (min_le_left _ _).trans ((min_le_right _ _).trans ?_)
    clear * - hs hb hm
    omega
  · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
    clear * - hs hc hm
    omega
  · refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
    clear * - hs hd hm
    omega

/-- Sum arbitrary cell costs once a logarithmic span and a sufficient
chain length have been proved for each cell. The two indices j can differ. -/
theorem count_with {s : Finset ℕ} {U : Finset Cell}
    (limit fee : Cell → ℕ)
    (length_ok : ∀ t, limit t * (13*4000004)^(fee t) ≤ (rate t)^(fee t))
    (gap : ∀ {n m j k : ℕ}, 8 < j → j ≤ n/2 →
      (¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) →
      8 < k → k ≤ m/2 →
      (¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k)) →
      pairedProfile (levels n) = pairedProfile (levels m) →
      m < n^(limit (pairedProfile (levels n))))
    (hm : ∀ n ∈ s, pairedProfile (levels n) ∈ U)
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ ∑ t ∈ U, fee t := by
  let f := fun n => pairedProfile (levels n)
  have hf : (s : Set ℕ).MapsTo f U := fun n hn => hm n hn
  rw [card_eq_sum_card_fiberwise hf]
  refine sum_le_sum ?_
  intro t _
  let z := s.filter fun n => f n = t
  have sub : z ⊆ s := filter_subset _ _
  have eq {n : ℕ} (hn : n ∈ z) : pairedProfile (levels n) = t := (mem_filter.mp hn).2
  change z.card ≤ fee t
  rcases z.eq_empty_or_nonempty with hz | hz
  · simp [hz]
  let a := z.min' hz
  have ha : a ∈ z := z.min'_mem hz
  obtain ⟨j,hij,hj,h⟩ := hbad a (sub ha)
  have ha0 : 0 < a := by omega
  refine Layers.Potential.weighted_chain (s:=z) (A:=a) (Z:=limit t)
    (P:=rate t) (Q:=13*4000004) (L:=1) (H:=1) (fun _ => 1)
    ha0 (by decide) (by decide) (fun _ _ => ⟨le_rfl,le_rfl⟩) ?_ ?_ ?_
  · simpa only [mul_one,one_mul] using length_ok t
  · intro m hm'
    obtain ⟨l,hil,hl,h'⟩ := hbad m (sub hm')
    have hh := gap hij hj h hil hl h' ((eq ha).trans (eq hm').symm)
    rw [eq ha] at hh
    exact ⟨z.min'_le _ hm', hh⟩
  · intro n hn m hm' hlt
    obtain ⟨j₁,hi₁,hj₁,h₁⟩ := hbad n (sub hn)
    obtain ⟨j₂,hi₂,hj₂,h₂⟩ := hbad m (sub hm')
    have he := (eq hn).trans (eq hm').symm
    simp only [mul_one,rate]
    rcases le_total (16*4000004) (13*speed (reconstructed t)) with hw|hw
    · rw [max_eq_right hw, mul_comm 13 _, pow_mul, mul_comm 13 _, pow_mul m]
      have hu := ProfileSpeed.separation hi₁ hj₁ h₁ hi₂ hj₂ h₂ hlt he
      rw [eq hn] at hu
      exact Nat.pow_le_pow_left hu _
    · rw [max_eq_left hw, pow_mul, pow_mul m]
      exact Nat.pow_le_pow_left (Affine.separation hi₁ hj₁ h₁ hi₂ hj₂ h₂ hlt he) _

theorem count_on {s : Finset ℕ} {U : Finset Cell}
    (hm : ∀ n ∈ s, pairedProfile (levels n) ∈ U)
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ ∑ t ∈ U, cost t := by
  refine count_with (fun t => span (floorAt t)) cost cost_spec ?_ hm hbad
  intro n m j k hij hj h hik hk h' he
  exact upper hij hj h hik hk h' he (floor_spec hij hj h)

theorem count_ge_seven {s : Finset ℕ}
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 4746 := by
  have hb (n : ℕ) (hn : n ∈ s) : ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
    obtain ⟨i,j,hi,hij,hj,h⟩ := hbad n hn
    obtain rfl := failure_ge_seven hi hij hj h
    exact ⟨j,hij,hj,h⟩
  rw [← total_cost]
  refine count_on ?_ hb
  intro n hn
  obtain ⟨j,hij,hj,h⟩ := hb n hn
  exact stays_retained hij hj h (tables_of_failure hij hj h)

end Erdos699.Peaks.Eight.Transfer
