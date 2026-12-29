module

public import Erdos699.EightThreeEach
import all Erdos699.EightSixteenFree
import all Erdos699.EightGeoSignedAxisBound
import all Erdos699.EightMoreSingle
import all Erdos699.Eight025FullCaps
import all Erdos699.EightSoloPrimeStrongHeavy
import all Erdos699.EightSoloLoss
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Full rows and projected scores

Work on the complete integer triangle on every row except the one under
test. Keeping weak and unmarked points on the other rows avoids a loss
in the row estimates. Both families of parallel lines have unit capacity.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025 Conic025
open TwentyThree TwentyFour TwentyFour.Axis
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)

include hij hj hbad in
private theorem all_score {t : ℕ} (ht : t < 8) :
    (∏ s ∈ marks n j t, Nat.gcd (n-t) (j-s))^1000000 ≤
      n^((∑ s ∈ range (t+1), score n j (t,s)) + 8) := by
  have hs : marks n j t ⊆ range (t+1) :=
    fun _ hm => mem_range.mpr (Nat.lt_succ_of_le (mark_le hij hj hbad ht hm))
  have hc : (marks n j t).card ≤ 8 :=
    (card_le_card hs).trans ((card_range _).le.trans ht)
  have hm := sum_le_sum_of_subset_of_nonneg (f:=fun s => score n j (t,s))
    hs (fun _ _ _ => Nat.zero_le _)
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < n) (Nat.add_le_add hm hc))
  rw [show (marks n j t).card = ∑ _s ∈ marks n j t, 1 by simp,
    ← sum_add_distrib,← prod_pow_eq_pow_sum,← prod_pow]
  exact prod_le_prod fun _ _ => (Nat.lt_pow_succ_log_self (by omega : 1 < n) _).le

include hij hj hbad hr

theorem occupied_full {p t : ℕ} (hp : p ∈ Erdos699.Peaks.indices 8) (hslot : slot n p = t) :
    999990 ≤ low 9 1000000 n p + ∑ s ∈ range (t+1), score n j (t,s) := by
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
  have hq : n ≤ 840 * top n 9 p * Z := by
    rw [show 840 = 2*420 by decide, Nat.mul_assoc 2, Nat.mul_assoc 2]
    exact (show n ≤ 2*(n-t) by omega).trans (Nat.mul_le_mul_left _ hd)
  have hc := singleton_cap (p:=p) (e:=(∑ s ∈ range (t+1), score n j (t,s)) + 8)
    (t:=0) (by decide : 0 < 2) (by decide) (large hij hj hbad) (by omega) hq
    (all_score hij hj hbad ht)
  clear * - hc
  omega

theorem free_full {t : ℕ} (ht : t ∈ frees) :
    999990 ≤ ∑ s ∈ range (t+1), score n j (t,s) := by
  have hpl : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  change t ∈ ({3,4,6,7} : Finset ℕ) at ht
  have ht' : t < 8 := by simp at ht; omega
  let g := fun s => Nat.gcd (n-t) (j-s)
  let P := ∏ s ∈ marks n j t, g s
  have hp : 0 < P := prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ (by omega)
  have hd : n-t ∣ 420*P := by
    apply row_pay hij hj hbad ht' (free hpl ht)
    intro p hp s _ he
    exact dvd_prod_of_mem g (show s ∈ marks n j t from mem_image.mpr ⟨p,hp,he⟩)
  have ha : n ≤ 840*P := by
    have := Nat.le_of_dvd (Nat.mul_pos (by decide) hp) hd
    omega
  have hP : n^999999 < P^1000000 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=n)
    rw [← pow_succ']
    apply (Nat.pow_le_pow_left ha 1000000).trans_lt
    rw [mul_pow]
    exact Nat.mul_lt_mul_of_pos_right
      (Solo.small (by decide) (by decide : 840 ≤ 2^10) (large hij hj hbad)) (pow_pos hp _)
  have he := (Nat.pow_lt_pow_iff_right (by omega : 1 < n)).mp
    (hP.trans_le (all_score hij hj hbad ht'))
  clear * - he
  omega

theorem peak_limits :
    Quad.LE ⟨593500,616200,561400,622700⟩ (levels n) ∧
    (levels n).LE ⟨800899,820199,833899,844599⟩ ∧
    182999683 ≤ Quad.dot ⟨33,77,91,58⟩ (levels n) ∧
    265999545 ≤ Quad.dot ⟨55,116,110,101⟩ (levels n) := by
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
  have hh := PeakBoundary.range5102 hin hn hy h87 h118
  exact ⟨hh.1,hh.2.1,h87,h118⟩

theorem axis_full {S : Finset GridPt} (hb : ∀ p ∈ S, p.1 < 8 ∧ p.2 ≤ p.1)
    (side : Bool) (i : ℕ) (hi : i < 8) :
    massOf (charge (score n j) side i) S ≤ 1000002 := by
  let U := S.filter fun p => proj side p = i
  let X := if side then n-j-i else j-i
  have hx : 0 < X ∧ X ≤ n := by unfold X; split <;> omega
  have hu (p : GridPt) (hp : p ∈ U) : p.1 < 8 ∧ p.2 < 8 :=
    have h := hb p (mem_filter.mp hp).1; ⟨h.1,by omega⟩
  have hc : U.card ≤ 64 := by
    have hs : U ⊆ range 8 ×ˢ range 8 := fun p hp =>
      mem_product.mpr ⟨mem_range.mpr (hu p hp).1,mem_range.mpr (hu p hp).2⟩
    exact (card_le_card hs).trans (by simp)
  have hd : (∏ p ∈ U, Nat.gcd (n-p.1) (j-p.2)) ∣ 420^U.card * X := by
    have h := weighted_grid_overlap (m:=fun _ => 1) (X:=X) (by omega : 8 ≤ n)
      (by omega : 8 ≤ j) hu (by
        intro p hp
        rw [pow_one]
        have he := (mem_filter.mp hp).2
        obtain ⟨ht,hp'⟩ := hb p (mem_filter.mp hp).1
        cases side
        · change p.2 = i at he
          change _ ∣ j-i
          rw [← he]
          exact Nat.gcd_dvd_right _ _
        · change p.1-p.2 = i at he
          change _ ∣ n-j-i
          rw [show n-j-i = (n-p.1)-(j-p.2) by omega]
          exact Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    simpa only [pow_one,sum_const,smul_eq_mul,mul_one] using h
  have h1 : (∏ p ∈ U, Nat.gcd (n-p.1) (j-p.2)) ≤ 2^576 * n :=
    (Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide) _) hx.1) hd).trans
      (Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) hc).trans (by decide)) hx.2)
  unfold massOf charge
  rw [← sum_filter]
  apply (Nat.pow_le_pow_iff_right (by omega : 1 < n)).mp
  refine le_trans (b:=(∏ p ∈ U, Nat.gcd (n-p.1) (j-p.2))^1000000) ?_ ?_
  · rw [← prod_pow,← prod_pow_eq_pow_sum]
    refine prod_le_prod fun p hp => Nat.pow_log_le_self n ?_
    have := (hu p hp).1
    exact (pow_pos (Nat.gcd_pos_of_pos_left _ (by omega)) _).ne'
  exact Axis.scale (by decide) (PeakBoundary.triple_large hij hj hbad (Or.inr (Or.inl hr))) h1

theorem score_full {S : Finset GridPt} (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    {k : ℕ} (hk : k ≤ 17) (m : GridPt → ℕ)
    (ht : (∑ p ∈ S, m p * (m p + 1) / 2) ≤ TwentyFour.budget k) :
    (∑ p ∈ S, m p * TwentyThree.score n j p) ≤ 1000000*k+12 := by
  by_contra! h
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  suffices hr' : ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ k ∧ (∀ d, (F.coeff d).natAbs ≤ 2^3825) ∧
      eval ![(n:ℤ),(j:ℤ)] F = 0 by
    obtain ⟨F,hf,hd,hb,hz⟩ := hr'
    exact Geo.High.degree_seventeen hij hj hbad hr hf (hd.trans hk)
      (fun e => (hb e).trans (Nat.pow_le_pow_right (by decide) (by decide : 3825 ≤ 3840))) hz
  apply exact_root (PeakBoundary.triple_large hij hj hbad hp) hij.le (by omega)
    (hk.trans (by decide)) hg ht
  refine (Nat.pow_lt_pow_right (by omega : 1 < n) h).trans_le ?_
  rw [← prod_pow_eq_pow_sum,← prod_pow]
  refine prod_le_prod fun p hp => ?_
  have hpos : 0 < Nat.gcd (n-p.1) (j-p.2) :=
    Nat.gcd_pos_of_pos_left _ (by have := (hg p hp).1; omega)
  rw [← pow_mul, Nat.mul_comm (m p) 1000000, pow_mul _ 1000000, Nat.mul_comm (m p), pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self n (pow_pos hpos _).ne') _

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
