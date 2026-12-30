module

public import Erdos699.EightTangentPolynomial
public import Erdos699.EightUniformTwentySeven
public import Erdos699.EightDecicRoot

/-! # Nonvanishing of the directional polynomial in placement 5102

The degree bound is chosen to use the existing nonvanishing theorem.
Each point has a baseline order, even when neither direction lifts.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil
open Finset MvPolynomial Residual
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 1000000000

def valAt (G : Biv) (n j : ℕ) := (eval ![(n:ℤ),(j:ℤ)] G).natAbs

theorem low_order {G : Biv} {V : Field} (hf : fitsBoth G V)
    {n j t s q : ℕ} (ht : t < 8) (hs : s ≤ t) (htn : t ≤ n) (hsj : s ≤ j)
    (hx : q ∣ n-t) (hy : q ∣ j-s) :
    q^(orders t - orders t/3) ∣ valAt G n j := by
  apply dvd_trans (pow_dvd_pow_of_dvd (Nat.dvd_gcd hx hy) _)
  apply eval_dvd_jet htn hsj
  intro d hd
  have he : expPair (d 0 + d 1 - d 1) (d 1) = d := by
    ext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp
  have hw := (hf t s ht hs).1 _ hd (d 1) (Nat.le_add_left _ _)
  rwa [entry,he] at hw

theorem witness {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (V : Field)
    (hv : ∀ t s u : ℕ, t < 8 → s ≤ t → u < 2 → small (V t s u)) :
    ∃ G : Biv, 0 < valAt G n j ∧ valAt G n j ≤ 2^3900 * n^27 ∧ fitsBoth G V := by
  obtain ⟨G,hg,hd,hb,hf⟩ := polynomial V hv
  have hw := Geo.High.degree_twentyseven hij hj hbad hr hg hd hb
  refine ⟨G,Int.natAbs_pos.mpr hw,?_,hf⟩
  exact grid_value hd hb (L:=52) (by rw [indices_card]; decide +kernel) (by omega) (by omega)

end Erdos699.Peaks.Eight.Quint.Pencil
