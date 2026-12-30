module

public import Erdos699.EightTangentStrong

/-! # Local divisibility with independently weighted residue points

At each point the lowest nonzero layer has order at least h-b.
Contact along either direction supplies up to b more powers, with
the missing part charged to that point's factor in the product.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Focus
open Finset Slots Residual
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 2200000

def fits (G : Biv) (V : Field) (h b : ℕ → ℕ → ℕ) : Prop :=
  ∀ t s : ℕ, t < 8 → s ≤ t →
    (∀ k < h t s - b t s, ∀ i ≤ k, entry G t s k i = 0) ∧
    (∀ u < 2, contact G t s (h t s) (V t s u))

def loss (n j : ℕ) (V : Field) (b : ℕ → ℕ → ℕ) : ℕ :=
  ∏ t ∈ range 8, ∏ s ∈ range (t+1), cellMass n j t s V ^ b t s

theorem loss_pos (n j : ℕ) (V : Field) (b : ℕ → ℕ → ℕ) : 0 < loss n j V b := by
  apply prod_pos
  intro t _
  apply prod_pos
  intro s _
  exact pow_pos (cellMass_pos n j t s V) _

private theorem baseline {G : Biv} {n j t s q m : ℕ}
    (htn : t ≤ n) (hsj : s ≤ j) (hx : q ∣ n-t) (hy : q ∣ j-s)
    (hl : ∀ k < m, ∀ i ≤ k, entry G t s k i = 0) :
    q^m ∣ valAt G n j := by
  apply dvd_trans (pow_dvd_pow_of_dvd (Nat.dvd_gcd hx hy) _)
  apply eval_dvd_jet htn hsj
  intro d hd
  have he : expPair (d 0 + d 1 - d 1) (d 1) = d := by
    ext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp
  have hw := hl _ hd (d 1) (Nat.le_add_left _ _)
  rwa [entry,he] at hw

theorem local_dvd {n j p t s : ℕ} {G : Biv} {V : Field} {h b : ℕ → ℕ → ℕ}
    (hf : fits G V h b) (hbn : b t s ≤ h t s) (ht : t < 8) (hs : s ≤ t)
    (htn : t ≤ n) (hsj : s ≤ j) (hp : p ∈ cellSet n j t s) :
    top n 8 p ^ h t s ∣ valAt G n j * loss n j V b := by
  obtain ⟨_,_,hn,hj⟩ := cell_prime hp
  obtain ⟨hl,hc⟩ := hf t s ht hs
  let e := depth n 8 p
  let r := taken V n j p t s e
  have hx : p^e ∣ n-t := hn ▸ slot_dvd n p
  have hy : p^e ∣ j-s := hj ▸ (show top n 8 p ∣ j - j % top n 8 p from Nat.dvd_sub_mod j)
  have hr : r ≤ e := Nat.findGreatest_le _
  have ha : hits V n j p t s e r := Nat.findGreatest_spec (Nat.zero_le _) (Or.inl rfl)
  have hm : p^(e-r) ∣ cellMass n j t s V :=
    dvd_prod_of_mem (fun a => a^(depth n 8 a - taken V n j a t s (depth n 8 a))) hp
  have hpay : (p^(e-r))^(b t s) ∣ loss n j V b := by
    apply dvd_trans (pow_dvd_pow_of_dvd hm (b t s))
    apply dvd_trans (dvd_prod_of_mem (fun i => cellMass n j t i V ^ b t i)
      (mem_range.mpr (Nat.lt_succ_of_le hs)))
    exact dvd_prod_of_mem (fun a => ∏ i ∈ range (a+1), cellMass n j a i V ^ b a i)
      (mem_range.mpr ht)
  apply dvd_trans _ (Nat.mul_dvd_mul (dvd_refl (valAt G n j)) hpay)
  rcases ha with hz|⟨u,hu,hco,hd⟩
  · have hw := Nat.mul_dvd_mul (baseline htn hsj hx hy hl) (dvd_refl ((p^e)^(b t s)))
    rw [← pow_add,Nat.sub_add_cancel hbn] at hw
    rw [hz,Nat.sub_zero]
    exact hw
  exact eval_partial_at htn hsj hx hy hr hco hd (hc u hu) hl

end Erdos699.Peaks.Eight.Quint.Pencil.Focus
