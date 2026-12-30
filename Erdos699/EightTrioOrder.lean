module

public import Erdos699.EightTrioDefs

/-! # Local orders for three prescribed directions

Each prime uses the largest extra order attained in any one of the
three directions. The weighted product supplies the remaining powers.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Trio
open Finset Slots Residual
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 2200000

def fits (G : Biv) (V : Field) : Prop :=
  ∀ t s : ℕ, t < 8 → s ≤ t →
    (∀ k < jet t s - cost t s, ∀ i ≤ k, entry G t s k i = 0) ∧
    (∀ u < 3, contact G t s (jet t s) (V t s u))

def hit (V : Field) (n j p t s e r : ℕ) : Prop :=
  r = 0 ∨ ∃ u : ℕ, u < 3 ∧ Nat.Coprime (V t s u).1 (p^e) ∧
    p^(e+r) ∣ Nat.dist ((V t s u).1*(j-s)) ((V t s u).2*(n-t))

def takeAt (V : Field) (n j p t s e : ℕ) : ℕ :=
  Nat.findGreatest (hit V n j p t s e) e

def amount (n j t s : ℕ) (V : Field) : ℕ :=
  ∏ p ∈ cellSet n j t s, p^(depth n 8 p - takeAt V n j p t s (depth n 8 p))

def loss (n j : ℕ) (V : Field) : ℕ :=
  ∏ t ∈ range 8, ∏ s ∈ range (t+1), amount n j t s V ^ cost t s

theorem amount_pos (n j t s : ℕ) (V : Field) : 0 < amount n j t s V := by
  apply prod_pos
  intro p hp
  exact pow_pos (cell_prime hp).1.pos _

theorem loss_pos (n j : ℕ) (V : Field) : 0 < loss n j V := by
  apply prod_pos
  intro t _
  apply prod_pos
  intro s _
  exact pow_pos (amount_pos n j t s V) _

private theorem takeAt_le_of_eq {n j p t s e : ℕ} {V W : Field}
    (h : ∀ u < 3, V t s u = W t s u) :
    takeAt V n j p t s e ≤ takeAt W n j p t s e := by
  apply Nat.findGreatest_mono_left
  intro r hr
  rcases hr with hz|⟨u,hu,hc,hd⟩
  · exact Or.inl hz
  rw [h u hu] at hc hd
  exact Or.inr ⟨u,hu,hc,hd⟩

theorem amount_congr {n j t s : ℕ} {V W : Field}
    (h : ∀ u < 3, V t s u = W t s u) : amount n j t s V = amount n j t s W := by
  apply prod_congr rfl
  intro p _
  have he : takeAt V n j p t s (depth n 8 p) = takeAt W n j p t s (depth n 8 p) :=
    le_antisymm (takeAt_le_of_eq h) (takeAt_le_of_eq (fun u hu => (h u hu).symm))
  rw [he]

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

theorem local_dvd {n j p t s : ℕ} {G : Biv} {V : Field}
    (hf : fits G V) (ht : t < 8) (hs : s ≤ t)
    (htn : t ≤ n) (hsj : s ≤ j) (hp : p ∈ cellSet n j t s) :
    top n 8 p ^ jet t s ∣ valAt G n j * loss n j V := by
  obtain ⟨_,_,hn,hj⟩ := cell_prime hp
  obtain ⟨hl,hc⟩ := hf t s ht hs
  let e := depth n 8 p
  let r := takeAt V n j p t s e
  have hx : p^e ∣ n-t := hn ▸ slot_dvd n p
  have hy : p^e ∣ j-s := hj ▸ (show top n 8 p ∣ j - j % top n 8 p from Nat.dvd_sub_mod j)
  have hr : r ≤ e := Nat.findGreatest_le _
  have ha : hit V n j p t s e r := Nat.findGreatest_spec (Nat.zero_le _) (Or.inl rfl)
  have hm : p^(e-r) ∣ amount n j t s V :=
    dvd_prod_of_mem (fun a => a^(depth n 8 a - takeAt V n j a t s (depth n 8 a))) hp
  have hpay : (p^(e-r))^(cost t s) ∣ loss n j V := by
    apply dvd_trans (pow_dvd_pow_of_dvd hm (cost t s))
    apply dvd_trans (dvd_prod_of_mem (fun i => amount n j t i V ^ cost t i)
      (mem_range.mpr (Nat.lt_succ_of_le hs)))
    exact dvd_prod_of_mem (fun a => ∏ i ∈ range (a+1), amount n j a i V ^ cost a i)
      (mem_range.mpr ht)
  apply dvd_trans _ (Nat.mul_dvd_mul (dvd_refl (valAt G n j)) hpay)
  rcases ha with hz|⟨u,hu,hco,hd⟩
  · have hw := Nat.mul_dvd_mul (baseline htn hsj hx hy hl) (dvd_refl ((p^e)^(cost t s)))
    rw [← pow_add,Nat.sub_add_cancel (cost_le t s)] at hw
    rw [hz,Nat.sub_zero]
    exact hw
  exact eval_partial_at htn hsj hx hy hr hco hd (hc u hu) hl

end Erdos699.Peaks.Eight.Quint.Pencil.Trio
