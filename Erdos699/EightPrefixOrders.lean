module

public import Erdos699.EightSevenTenth5102

/-! # Exact prime powers on an initial segment of a binomial row -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Residual
open Slots Nine Finset ShortSpan

set_option Elab.async false
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 1000000000

/-- Maximum order of a weighted binomial coefficient in columns 1 to t+1. -/
def prefixOrder (x t p : ℕ) :=
  (range (t+1)).sup fun s => (x.choose (s+1) * (s+1)).factorization p

private theorem prefix_le {x t p a : ℕ} (hp : p.Prime) (ht : t < x)
    (h : ∀ u ≤ t, ¬p^(a+1) ∣ x-u) : prefixOrder x t p ≤ a := by
  refine Finset.sup_le fun s hs => ?_
  have hsx := Nat.le_of_lt_succ (mem_range.mp hs)
  let k := s+1
  have hk : k ≤ x := by dsimp [k]; omega
  have hk' : k ≤ t+1 := Nat.succ_le_succ hsx
  have hk0 : k ≠ 0 := Nat.succ_ne_zero _
  have hr : t < x % p^(a+1) := by
    by_contra! he
    exact h _ he (Nat.dvd_sub_mod x)
  have hl : k.factorization p ≤ a := by
    by_contra! he
    have hd := (hp.pow_dvd_iff_le_factorization hk0).mpr he
    have hw : p^(a+1) ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hd
    have hm := Nat.mod_lt x (pow_pos hp.pos (a+1))
    omega
  change (x.choose k * k).factorization p ≤ a
  rw [Nat.factorization_mul (Nat.choose_pos hk).ne' hk0, add_apply,
    Nat.factorization_choose hp hk (b := Nat.log p x + 1) (Nat.lt_succ_self _)]
  refine Nat.add_le_of_le_sub hl ?_
  rw [show a - k.factorization p = (Ico (k.factorization p + 1) (a+1)).card by
    rw [Nat.card_Ico]; omega]
  refine card_le_card ?_
  intro r hmem
  have hc := (mem_filter.mp hmem).2
  have hq := Nat.mod_lt (x-k) (pow_pos hp.pos r)
  have hz := Nat.mod_lt k (pow_pos hp.pos r)
  refine mem_Ico.mpr ⟨?_, ?_⟩
  · by_contra! he
    have hd := (hp.pow_dvd_iff_le_factorization hk0).mpr (Nat.le_of_lt_succ he)
    rw [Nat.mod_eq_zero_of_dvd hd, Nat.zero_add] at hc
    exact hq.not_ge hc
  by_contra! he
  have hm := Nat.add_mod k (x-k) (p^r)
  rw [Nat.add_sub_of_le hk, Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega : k % p^r + (x-k) % p^r - p^r < p^r)] at hm
  have hmk := Nat.mod_le k (p^r)
  apply h (x % p^r) (by omega)
  exact (pow_dvd_pow p he).trans (Nat.dvd_sub_mod x)

private theorem le_prefix {x t p a u : ℕ} (hp : p.Prime) (ht : t < x)
    (hu : u ≤ t) (hd : p^a ∣ x-u) : a ≤ prefixOrder x t p := by
  refine le_trans ?_ (le_sup (f := fun s => (x.choose (s+1) * (s+1)).factorization p)
    (mem_range.mpr (Nat.lt_succ_of_le hu)))
  rw [Nat.choose_succ_right_eq]
  apply (hp.pow_dvd_iff_le_factorization
    (Nat.mul_pos (Nat.choose_pos (by omega : u ≤ x)) (by omega : 0 < x-u)).ne').mp
  exact dvd_mul_of_dvd_right hd _

/-- The first carry beyond the shared order cuts off every larger order.
A maximizing offset also attains that order on the reflected side. -/
theorem both_prefix_orders {n j p t : ℕ} (hp : p.Prime) (ht : t < j) (hj : j ≤ n/2)
    (hd : top n 8 p ∣ n-t) (ha : shared n j t p < depth n 8 p) :
    prefixOrder j t p = shared n j t p ∧ prefixOrder (n-j) t p = shared n j t p := by
  let a := shared n j t p
  have hc := residual_carry (j:=j) hp (by omega : t < n) hd (Nat.lt_succ_self _) ha
  have hm : ∀ s ≤ t, ¬p^(a+1) ∣ j-s := by
    intro s h hs
    have he : j % p^(a+1) = s % p^(a+1) :=
      ((Nat.modEq_iff_dvd' (by omega : s ≤ j)).mpr hs).symm
    exact hc.not_ge (he.trans_le ((Nat.mod_le _ _).trans h))
  have hn : ∀ s ≤ t, ¬p^(a+1) ∣ n-j-s := by
    intro s h hs
    have he := Nat.dvd_sub (show p^(a+1) ∣ n-t from (pow_dvd_pow p ha).trans hd) hs
    rw [show n-t-(n-j-s) = j-(t-s) by omega] at he
    exact hm (t-s) (by omega) he
  obtain ⟨u,hu,he⟩ := exists_mem_eq_sup (range (t+1)) (by simp)
    (fun u => (Nat.gcd (n-t) (j-u)).factorization p)
  have hu' := Nat.le_of_lt_succ (mem_range.mp hu)
  have hw : p^a ∣ Nat.gcd (n-t) (j-u) := by
    unfold a shared
    rw [he]
    exact Nat.ordProj_dvd _ _
  have hleft := hw.trans (Nat.gcd_dvd_right _ _)
  have hright := Nat.dvd_sub (hw.trans (Nat.gcd_dvd_left _ _)) hleft
  rw [show n-t-(j-u) = n-j-(t-u) by omega] at hright
  have ht' : t < n-j := by omega
  exact ⟨le_antisymm (prefix_le hp ht hm) (le_prefix hp ht hu' hleft),
    le_antisymm (prefix_le hp ht' hn) (le_prefix hp ht' (Nat.sub_le t u) hright)⟩

end Erdos699.Peaks.Eight.Residual
