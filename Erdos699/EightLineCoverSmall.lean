module

public import Erdos699.EightLineCoverLoss

/-!
# Line covers omitting points of bounded gcd

At a missed point, all large prime powers attached to that point divide
the same grid gcd. Across all 36 points they are pairwise coprime. Thus
each point costs at most one copy of the corresponding gcd bound, even
if several primes have the same mark.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.LineCover
open Finset Slots PairMass

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

variable {n j m : ℕ} {L : List Line}

private theorem charge {M : ℕ} {P : Finset ℕ} (hp : P ⊆ primes n)
    (hd : ∀ p ∈ P, top n 8 p ∣ M) : (∏ p ∈ P, top n 8 p) ∣ M := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p S hs ih =>
    have hp' := hp (mem_insert_self p S)
    have hsub := (subset_insert p S).trans hp
    have hc : (top n 8 p).Coprime (∏ q ∈ S, top n 8 q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact ((Nat.coprime_primes (PairMass.mem hp').1 (PairMass.mem (hsub hq)).1).mpr
        (by rintro rfl; contradiction)).pow _ _
    rw [prod_insert hs]
    exact hc.mul_dvd_of_dvd_of_dvd (hd p (mem_insert_self _ _))
      (ih hsub fun q hq => hd q (mem_insert_of_mem hq))

/-- A separate positive cap may be used at each triangular grid point. -/
theorem loss_le_grid (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {B : ℕ → ℕ → ℕ} (hb : ∀ t < 8, ∀ s ≤ t, 0 < B t s)
    (hc : ∀ t : ℕ, t < 8 → ∀ s ∈ marks n j t,
      B t s < Nat.gcd (n-t) (j-s) → m ≤ L.countP (hit t s)) :
    loss n j m L ≤ ∏ t ∈ range 8, ∏ s ∈ range (t+1), B t s := by
  let G := fun t s => min (Nat.gcd (n-t) (j-s)) (B t s)
  have hpos : 0 < ∏ t ∈ range 8, ∏ s ∈ range (t+1), G t s := by
    apply prod_pos
    intro t ht
    have ht' := mem_range.mp ht
    apply prod_pos
    intro s hs
    have hs' := mem_range.mp hs
    exact lt_min (Nat.gcd_pos_of_pos_left _ (by omega)) (hb t ht' s (by omega))
  refine le_trans ?_ (prod_le_prod (s := range 8) (f := fun t => ∏ s ∈ range (t+1), G t s)
    fun t _ => prod_le_prod fun s _ => min_le_right _ _)
  apply Nat.le_of_dvd hpos
  apply charge (n:=n) (filter_subset _ _)
  intro p hp
  obtain ⟨hp,hl⟩ := mem_filter.mp hp
  obtain ⟨ht,hs,hdn,hdj,_⟩ := point hij hj hbad hp
  have hmk : j%p ∈ marks n j (n%p) := by
    obtain ⟨hpr,h8,_⟩ := PairMass.mem hp
    exact mem_image.mpr ⟨p,mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hpr,Nat.dvd_sub_mod n,by omega⟩,h8⟩,rfl⟩
  have hg : Nat.gcd (n-n%p) (j-j%p) ≤ B (n%p) (j%p) :=
    le_of_not_gt fun h => hl.not_ge (hc _ ht _ hmk h)
  have hd : top n 8 p ∣ G (n%p) (j%p) := by
    rw [show G (n%p) (j%p) = _ from min_eq_left hg]
    exact Nat.dvd_gcd hdn hdj
  exact (hd.trans (dvd_prod_of_mem (G (n%p)) (mem_range.mpr (by omega)))).trans
    (dvd_prod_of_mem (fun t => ∏ s ∈ range (t+1), G t s) (mem_range.mpr ht))

theorem loss_le_pow (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {B : ℕ} (hb : 0 < B)
    (hc : ∀ t : ℕ, t < 8 → ∀ s ∈ marks n j t,
      B < Nat.gcd (n-t) (j-s) → m ≤ L.countP (hit t s)) :
    loss n j m L ≤ B^36 := by
  refine (loss_le_grid (B:=fun _ _ => B) hij hj hbad (fun _ _ _ _ => hb) hc).trans_eq ?_
  simp only [prod_const, card_range]
  rw [prod_pow_eq_pow_sum]
  exact congrArg (fun a : ℕ => B^a) (by decide +kernel : ∑ t ∈ range 8, (t+1) = 36)

theorem impossible_small (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {m b : ℕ} {L : List Line} (hm : 0 < m) (hlen : L.length ≤ 5*m)
    (hl : ∀ l ∈ L, valid l) (hb : b ≤ 199750)
    (hc : ∀ t : ℕ, t < 8 → ∀ s ∈ marks n j t,
      2^b < Nat.gcd (n-t) (j-s) → m ≤ L.countP (hit t s)) : False := by
  have h := loss_le_pow hij hj hbad (by exact pow_pos (by decide : 0 < 2) b) hc
  rw [← pow_mul] at h
  exact impossible_loss hij hj hbad hm hlen hl (by omega : b*36 ≤ 7191000) h

end Erdos699.Peaks.Eight.LineCover
