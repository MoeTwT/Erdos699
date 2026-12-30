module

public import Erdos699.EightAdaptDefs
public import Erdos699.EightFocusOrder
public import Erdos699.EightFocusSides
public import Erdos699.EightFocusPrice

/-! # The four peak comparison with an arbitrary exceptional set

The column factors and the four peak weights are unchanged. The
exceptional cells receive full ordinary multiplicity, so they do
not occur in the product of missing powers.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Adapt
open Finset MvPolynomial Slots Residual Focus
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1000000000

theorem cost_le (S : Finset (ℕ × ℕ)) (t s : ℕ) : Adapt.cost S t s ≤ jet t s := by
  unfold Adapt.cost
  split <;> omega

variable {S : Finset (ℕ × ℕ)} {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad

theorem order_bound {G : Biv} {V : Field} (hG : fits G V jet (Adapt.cost S))
    (hf : 0 < valAt G n j * Focus.loss n j V (Adapt.cost S) * sides n j)
    (p t : ℕ) (hp : p.Prime) (hp8 : 8 ≤ p) (ht : t < 8) (hd : top n 8 p ∣ n-t) :
    weight t * depth n 8 p ≤ (valAt G n j * Focus.loss n j V (Adapt.cost S) * sides n j).factorization p := by
  rcases Nat.eq_zero_or_pos (depth n 8 p) with he|he
  · simp only [he,Nat.mul_zero,Nat.zero_le]
  have h8 : 8 < p := lt_of_le_of_ne hp8 (by rintro rfl; exact (by decide : ¬Nat.Prime 8) hp)
  obtain ⟨ht',hs,hc⟩ := LiftDigit.label_of_top hij hj hbad hp h8 ht hd he
  let s := j % top n 8 p
  have hmem : p ∈ cellSet n j t s :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp,hc,Nat.choose_ne_zero (by omega)⟩,h8⟩,ht'⟩,rfl⟩
  have hlocal := local_dvd hG (Adapt.cost_le S t s) ht hs (by omega) (Nat.mod_le j _) hmem
  apply (hp.pow_dvd_iff_le_factorization hf.ne').mp
  rw [Nat.mul_comm,pow_mul]
  exact paste hij hj ht hs hd (Nat.dvd_sub_mod j) hlocal

include hr

theorem loss_bound {V : Field}
    (hex : ∃ G : Biv, G ≠ 0 ∧ G.totalDegree ≤ 27 ∧ (∀ e, (G.coeff e).natAbs ≤ 2^3848) ∧
      fits G V jet (Adapt.cost S)) :
    n^76715 < Focus.loss n j V (Adapt.cost S) ^ 1000000 := by
  obtain ⟨G,hg,hd,hb,hG⟩ := hex
  have hval : 0 < valAt G n j :=
    Int.natAbs_pos.mpr (Geo.High.degree_twentyseven hij hj hbad hr hg hd hb)
  have heval : valAt G n j ≤ 2^3900 * n^27 :=
    grid_value hd hb (L:=52) (by rw [indices_card]; decide +kernel) (by omega) (by omega)
  have hf := Nat.mul_pos (Nat.mul_pos hval (Focus.loss_pos n j V (Adapt.cost S))) (sides_pos hij hj)
  apply lt_of_not_ge
  intro hl
  apply focus_price hij hj hbad hr hf _ hl (Adapt.order_bound hij hj hbad hG hf)
  apply (Nat.mul_le_mul (Nat.mul_le_mul_right _ heval) (sides_le hj)).trans
  rw [Nat.mul_right_comm (2^3900) (n^27),Nat.mul_assoc (2^3900 * Focus.loss n j V (Adapt.cost S)),← pow_add]

end Erdos699.Peaks.Eight.Quint.Pencil.Adapt
