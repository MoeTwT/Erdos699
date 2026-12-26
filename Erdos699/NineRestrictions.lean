module

public import Erdos699.NineInitial
public import Erdos699.NineEnvelope
public import Erdos699.NinePosition

/-!
# Necessary conditions for failure in column nine

Every choice of peak positions occupies each of the first three slots.
The fourth prime can still coincide with an earlier prime, and all
permutations of the positions remain possible at this stage.
-/

@[expose] public section
namespace Erdos699
open Peaks Peaks.Slots Peaks.Nine Finset

set_option exponentiation.threshold 1000000000

def NineRestrictions (n : ℕ) : Prop :=
  2^100000000 ≤ n ∧ (levels n).sum ≤ 3025000 ∧
    ∀ pos : ℕ → ℕ, (∀ p, pos p < 9) → (∀ p, top n 9 p ∣ n-pos p) →
      79160 ≤ loadAt n pos 0 ∧ 99991 ≤ loadAt n pos 1 ∧ 14991 ≤ loadAt n pos 2 ∧
      ∀ t < 3, ∃ p ∈ indices 9, pos p = t ∧ 0 < low 9 1000000 n p

private theorem occupied {n s : ℕ} {pos : ℕ → ℕ} (h : 0 < loadAt n pos s) :
    ∃ p ∈ indices 9, pos p = s ∧ 0 < low 9 1000000 n p := by
  by_contra! h0
  have hz : loadAt n pos s = 0 := by
    unfold loadAt
    apply sum_eq_zero
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have := h0 p hp he
    omega
  exact (Nat.ne_of_gt h) hz

theorem nine_restrictions {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j)) :
    NineRestrictions n := by
  have hn14 : 14 ≤ n := by omega
  have hn : 2^100000000 ≤ n := le_of_not_gt fun h => hbad (nine_initial hij hj h)
  have hs := Envelope.total_le hn hn14
  refine ⟨hn, hs, ?_⟩
  intro pos ht hd
  obtain ⟨h0,h1,h2⟩ := forced_loads hij hj ht hd hbad hn hs
  refine ⟨h0,h1,h2,?_⟩
  clear hn
  intro t h
  apply occupied
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl|rfl|rfl <;> omega

private theorem two_left {n : ℕ} {pos : ℕ → ℕ} {t u v : ℕ}
    (hu : ∃ p ∈ indices 9, pos p = u ∧ 0 < low 9 1000000 n p)
    (hv : ∃ p ∈ indices 9, pos p = v ∧ 0 < low 9 1000000 n p)
    (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v) :
    ((indices 9).filter fun p => pos p = t).card ≤ 2 := by
  obtain ⟨p,hp,he,_⟩ := hu
  obtain ⟨q,hq,hf,_⟩ := hv
  have hq' : q ∈ (indices 9).erase p :=
    mem_erase.mpr ⟨by rintro rfl; exact huv (he.symm.trans hf), hq⟩
  have hsub : ((indices 9).filter fun x => pos x = t) ⊆ ((indices 9).erase p).erase q := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨by rintro rfl; exact htv (hx'.symm.trans hf),
      mem_erase.mpr ⟨by rintro rfl; exact htu (hx'.symm.trans he), hx⟩⟩
  refine (card_le_card hsub).trans ?_
  rw [card_erase_of_mem hq', card_erase_of_mem hp]
  decide +kernel

/-- A concrete lower bound on one small prime power in each of three consecutive terms. -/
theorem nine_prime_powers {n : ℕ} (h : NineRestrictions n) {t : ℕ} (ht : t < 3) :
    ∃ p k : ℕ, p.Prime ∧ p < 9 ∧ p^k ∣ n-t ∧
      n^(if t = 0 then 39580 else if t = 1 then 49996 else 7496) ≤ (p^k)^1000000 := by
  choose pos hl hd using fun p => locate (by decide : 1 ≤ 9) n p
  have hn : 0 < n := lt_of_lt_of_le (pow_pos (by decide : 0 < 2) _) h.1
  obtain ⟨h0,h1,h2,hocc⟩ := h.2.2 pos hl hd
  let s := (indices 9).filter fun p => pos p = t
  let b := if t = 0 then 39580 else if t = 1 then 49996 else 7496
  have hcard : s.card ≤ 2 := by
    have hu := hocc 0 (by decide)
    have hv := hocc 1 (by decide)
    have hw := hocc 2 (by decide)
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl|rfl|rfl
    · exact two_left hv hw (by decide) (by decide) (by decide)
    · exact two_left hu hw (by decide) (by decide) (by decide)
    · exact two_left hu hv (by decide) (by decide) (by decide)
  have hbig : 2*(b-1) < loadAt n pos t := by
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl|rfl|rfl <;> simp [b] <;> omega
  have hex : ∃ p ∈ s, b ≤ low 9 1000000 n p := by
    by_contra! hall
    have hsum : loadAt n pos t ≤ s.card • (b-1) :=
      sum_le_card_nsmul _ _ _ fun p hp => Nat.le_pred_of_lt (hall p hp)
    rw [smul_eq_mul] at hsum
    exact (not_le_of_gt hbig) (hsum.trans (Nat.mul_le_mul_right _ hcard))
  obtain ⟨p,hp,hb⟩ := hex
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨hr,prime⟩ := mem_filter.mp hp
  refine ⟨p,depth n 9 p,prime,mem_range.mp hr,?_,?_⟩
  · simpa only [he, top] using hd p
  · exact (Nat.pow_le_pow_right hn hb).trans (low_pow 9 1000000 n prime.pos)

end Erdos699
