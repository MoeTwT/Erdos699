module

public import Erdos699.EightMoreMass
public import Erdos699.EightSoloPrimeStrongDefs
public import Erdos699.EightConicCount
public import Erdos699.Eight025MarkProduct
public import Erdos699.Eight025FullCaps
import all Erdos699.Eight025FullCaps

/-!
# A single strong mark on an occupied row

For degree seven the origin alone will suffice. For degree eight, the
first two rows suffice in placements 2015 and 5102. In placement 1025
the peak for row one has a weaker bound, so we use rows two and five.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open Finset Slots Nine Solo ShortSpan Residual Quartic025

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

def singleBelow (n j t e : ℕ) : Prop :=
  ∃ s, strongMarks n j t = {s} ∧ (Nat.gcd (n-t) (j-s))^1000000 < n^e

variable {n j t e p : ℕ}

private theorem one_mark_product (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hu : singleBelow n j t e) :
    (∏ u ∈ marks n j t, Nat.gcd (n-t) (j-u))^1000000 ≤ n^(e + 1997*t) := by
  obtain ⟨s,he,hsmall⟩ := hu
  have hs : s ∈ marks n j t :=
    (mem_filter.mp (show s ∈ strongMarks n j t by rw [he]; exact mem_singleton_self s)).1
  have hsub : marks n j t ⊆ range (t+1) :=
    fun _ hu => mem_range.mpr (Nat.lt_succ_of_le (mark_le hij hj hbad ht hu))
  have hc : ((marks n j t).erase s).card ≤ t := by
    rw [card_erase_of_mem hs]
    have := (card_le_card hsub).trans (card_range _).le
    omega
  rw [← prod_pow, ← mul_prod_erase _ _ hs, pow_add]
  refine Nat.mul_le_mul hsmall.le ?_
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < n) (Nat.mul_le_mul_left 1997 hc))
  rw [pow_mul, ← prod_const]
  apply prod_le_prod
  intro u hu
  obtain ⟨hne,hm⟩ := mem_erase.mp hu
  apply le_of_not_gt
  intro hg
  have h : u ∈ strongMarks n j t := mem_filter.mpr ⟨hm,hg⟩
  rw [he] at h
  exact hne (mem_singleton.mp h)

private theorem singleton_cap {a Z : ℕ} (ha : 0 < a) (hk : 840 ≤ a^10)
    (hn : a^100000000 ≤ n) (hn1 : 1 < n) (hd : n ≤ 840 * top n 9 p * Z)
    (hz : Z^1000000 ≤ n^(e + 1997*t)) :
    1000000 ≤ low 9 1000000 n p + 2 + e + 1997*t := by
  have h840 : 840^1000000 ≤ n^1 := by
    rw [pow_one]
    apply (Nat.pow_le_pow_left hk 1000000).trans
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right ha (by decide : 10*1000000 ≤ 100000000)).trans hn
  have hP : top n 9 p ^ 1000000 ≤ n ^ levelAt 9 1000000 n p := Nat.le_pow_clog hn1 _
  have h := Nat.pow_le_pow_left hd 1000000
  rw [mul_pow, mul_pow] at h
  have h' := h.trans (Nat.mul_le_mul (Nat.mul_le_mul h840 hP) hz)
  rw [← pow_add, ← pow_add] at h'
  have hc := (Nat.pow_le_pow_iff_right hn1).mp h'
  clear * - hc
  unfold low
  omega

variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
include hij hj hbad hr

theorem no_single_cap (hp : p ∈ Erdos699.Peaks.indices 8) (hslot : slot n p = t)
    (hc : low 9 1000000 n p + 2 + e + 1997*t < 1000000) :
    ¬ singleBelow n j t e := by
  intro hu
  have ht : t < 8 := hslot ▸ slot_lt n p
  have hw : Three.placement (Quad.pack (slot n)) := by rw [slot_pack hij hj hbad]; exact hr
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
  apply hc.not_ge
  apply singleton_cap (by decide : 0 < 2) (by decide) (large hij hj hbad) (by omega) _
    (one_mark_product hij hj hbad ht hu)
  change n ≤ 840 * top n 9 p * Z
  rw [show 840 = 2*420 by decide, Nat.mul_assoc 2, Nat.mul_assoc 2]
  exact (show n ≤ 2*(n-t) by omega).trans (Nat.mul_le_mul_left _ hd)

theorem no_single_origin (he : e ≤ 166099) : ¬ singleBelow n j 0 e := by
  rintro ⟨s,hs,hg⟩
  have hm : s ∈ strongMarks n j 0 := by rw [hs]; exact mem_singleton_self s
  have hz := Nat.eq_zero_of_le_zero (mark_le hij hj hbad (by decide) (mem_filter.mp hm).1)
  rw [hz,Nat.sub_zero,Nat.sub_zero] at hg
  exact hg.not_ge ((Nat.pow_le_pow_right (by omega) he).trans (Conic025.gcd_power hij hj hbad hr))

theorem no_single_seven : ¬ singleBelow n j 0 164000 :=
  no_single_origin hij hj hbad hr (by decide)

theorem no_single_eight : ¬ singleBelow n j 0 150000 ∧
    (¬ singleBelow n j 1 150000 ∨
      (¬ singleBelow n j 2 150000 ∧ ¬ singleBelow n j 5 150000)) := by
  refine ⟨no_single_origin hij hj hbad hr (by decide),?_⟩
  have hw := slot_pack hij hj hbad
  have ht := slot_lt n
  have hd := slot_dvd n
  have hs : (Quad.pack (slot n)).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad hs (hd 2) (hd 3) (hd 5) (hd 7)
  have hn := PeakBoundary.triple_large hij hj hbad hr
  have hy : (levels n).LE (levels n) := ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  have hv := vector_le n j (slot n)
  have h87 := (lower87 hij hj hbad ht hd hw (by
    rcases hr with r|r|r <;> rw [r] <;> decide +kernel)).trans (Quad.dot_mono _ hv)
  have h118 := (lower118 hij hj hbad ht hd hw (by
    rcases hr with r|r|r <;> rw [r] <;> decide +kernel)).trans (Quad.dot_mono _ hv)
  have exclude := fun {p t : ℕ} => no_single_cap (p:=p) (t:=t) (e:=150000) hij hj hbad hr
  rcases hr with r|r|r <;> rw [r] at h87 h118 hw
  · have h : low 9 1000000 n 5 ≤ 828499 := (PeakBoundary.range2015 hin hn hy h87 h118).2.1.2.2.1
    exact Or.inl (exclude (p:=5) (by decide) (congrArg Quad.c hw) (by clear * - h; omega))
  · have h : low 9 1000000 n 3 ≤ 820199 := (PeakBoundary.range5102 hin hn hy h87 h118).2.1.2.1
    exact Or.inl (exclude (p:=3) (by decide) (congrArg Quad.b hw) (by clear * - h; omega))
  · have h := (PeakBoundary.range1025 hin hn hy h87 h118).2.1
    have h5 : low 9 1000000 n 5 ≤ 776499 := h.2.2.1
    have h7 : low 9 1000000 n 7 ≤ 829699 := h.2.2.2
    exact Or.inr ⟨exclude (p:=5) (by decide) (congrArg Quad.c hw) (by clear * - h5; omega),
      exclude (p:=7) (by decide) (congrArg Quad.d hw) (by clear * - h7; omega)⟩

end Erdos699.Peaks.Eight.Quint
