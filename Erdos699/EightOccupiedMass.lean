module

public import Erdos699.EightFreeShape
public import Erdos699.EightBalanceCorner
import all Erdos699.EightMoreSingle
import all Erdos699.Eight025FullCaps

/-! # From the small prime powers to the mass on any occupied row -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive
open Finset Slots Nine Solo ShortSpan Residual Quartic025 TwentyThree
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem occupied_mass {p t : ℕ} (hp : p ∈ Erdos699.Peaks.indices 8) (hslot : slot n p = t) :
    1000000 ≤ low 9 1000000 n p + 2 + massOf (score n j) (rowPoints n j t) +
      (rowPoints n j t).card + 1997*(t+1-(rowPoints n j t).card) := by
  have ht : t < 8 := hslot ▸ slot_lt n p
  have hw : Three.placement (Quad.pack (slot n)) := by
    rw [slot_pack hij hj hbad]; exact Or.inr (Or.inl hr)
  have hpeak (q : ℕ) (hq : q ∈ Erdos699.Peaks.indices 8) (he : slot n q = t) :
      top n 8 q ∣ top n 9 p := by
    obtain rfl := Quartic025.distinct hw hp hq (hslot.trans he.symm)
    apply pow_dvd_pow
    exact Finset.sup_le fun s hs => le_sup (f:=fun r => (n-r).factorization p)
      (range_mono (by decide : 8 ≤ 9) hs)
  let Z := ∏ u ∈ marks n j t, Nat.gcd (n-t) (j-u)
  have hZ : 0 < Z := prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ (by omega)
  have hP : 0 < top n 9 p := pow_pos (mem_filter.mp hp).2.pos _
  have hd : n-t ≤ 420 * top n 9 p * Z :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by decide) hP) hZ)
      (marks_product_dvd hij hj hbad ht hpeak)
  let g := fun u => Nat.gcd (n-t) (j-u)
  let W := (marks n j t).filter fun u => ¬n^1997 < (g u)^1000000
  let S := strongMarks n j t
  have hc : S.card + W.card ≤ t+1 := by
    have hs : marks n j t ⊆ range (t+1) := fun _ hm =>
      mem_range.mpr (Nat.lt_succ_of_le (mark_le hij hj hbad ht hm))
    apply le_trans _ ((card_le_card hs).trans (card_range (t+1)).le)
    exact (card_filter_add_card_filter_not (s:=marks n j t)
      (fun u => n^1997 < (g u)^1000000)).le
  have hq : n ≤ 840 * top n 9 p * Z := by
    rw [show 840 = 2*420 by decide, Nat.mul_assoc 2, Nat.mul_assoc 2]
    exact (show n ≤ 2*(n-t) by omega).trans (Nat.mul_le_mul_left _ hd)
  have hcap : Z^1000000 ≤ n^(massOf (score n j) (rowPoints n j t) +
      (rowPoints n j t).card + 1997*W.card) := by
    have he : Z = (∏ u ∈ S, g u) * (∏ u ∈ W, g u) :=
      (prod_filter_mul_prod_filter_not (marks n j t) (fun u => n^1997 < (g u)^1000000) g).symm
    rw [he,mul_pow,pow_add]
    apply Nat.mul_le_mul
    · have hone : (strongMarks n j t).card = ∑ _u ∈ strongMarks n j t, 1 := by simp
      rw [massOf,rowPoints_sum,rowPoints_card,hone,← sum_add_distrib,
        ← prod_pow_eq_pow_sum,← prod_pow]
      exact prod_le_prod (fun u _ => (Nat.lt_pow_succ_log_self (by omega : 1 < n) _).le)
    · rw [← prod_pow,pow_mul,← prod_const]
      exact prod_le_prod fun u hu => le_of_not_gt (mem_filter.mp hu).2
  have hx := singleton_cap (p:=p) (e:=massOf (score n j) (rowPoints n j t) +
      (rowPoints n j t).card) (t:=W.card) (by decide : 0 < 2) (by decide)
    (large hij hj hbad) (by omega) hq hcap
  rw [rowPoints_card] at hx ⊢
  change (strongMarks n j t).card + W.card ≤ t+1 at hc
  clear * - hx hc
  omega

theorem upper_levels : (levels n).LE ⟨800899,820199,833899,844599⟩ := by
  have hw := slot_pack hij hj hbad
  have ht := slot_lt n
  have hd := slot_dvd n
  have hs : (Quad.pack (slot n)).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad hs (hd 2) (hd 3) (hd 5) (hd 7)
  have hn := PeakBoundary.triple_large hij hj hbad (Or.inr (Or.inl hr))
  have hy : (levels n).LE (levels n) := ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  have hv := vector_le n j (slot n)
  have h87 := (lower87 hij hj hbad ht hd hw (by
    rw [hr]; decide +kernel)).trans (Quad.dot_mono _ hv)
  have h118 := (lower118 hij hj hbad ht hd hw (by
    rw [hr]; decide +kernel)).trans (Quad.dot_mono _ hv)
  rw [hr] at h87 h118
  exact (PeakBoundary.range5102 hin hn hy h87 h118).2.1

theorem first_mass : 450000 ≤ massOf (score n j) (rowPoints n j 0) +
    massOf (score n j) (rowPoints n j 1) := by
  have hs := slot_pack hij hj hbad
  rw [hr] at hs
  have ha := occupied_mass hij hj hbad hr (p:=5) (t:=0) (by decide) (congrArg Quad.c hs)
  have hb := occupied_mass hij hj hbad hr (p:=3) (t:=1) (by decide) (congrArg Quad.b hs)
  have hx := upper_levels hij hj hbad hr
  have he := (peak_data hij hj hbad hr).b
  have hc : low 9 1000000 n 5 ≤ 833899 := hx.2.2.1
  have hp : low 9 1000000 n 3 ≤ 820199 := hx.2.1
  change min (low 9 1000000 n 3) 706896 + min (low 9 1000000 n 5) 714196 < 1420610 at he
  have h0 := rowPoints_le hij hj hbad (by decide : 0 < 8)
  have h1 := rowPoints_le hij hj hbad (by decide : 1 < 8)
  clear * - ha hb he hc hp h0 h1
  omega

end Erdos699.Peaks.Eight.Quint.TwentyFive
