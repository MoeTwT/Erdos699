module

public import Erdos699.EightThirteenCaps
public import Erdos699.EightWeightSubsets
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The numerical alternatives for the two smallest available degrees -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyThree
open Finset

set_option Elab.async false
set_option maxHeartbeats 2000000

abbrev massOf (w : GridPt → ℕ) (U : Finset GridPt) := ∑ p ∈ U, w p

structure Frame (w : GridPt → ℕ) (S F O : Finset GridPt) : Prop where
  caps : Caps S w
  total : S.card = 23
  disj : Disjoint F O
  union : F ∪ O = S
  allLow : 5088860 ≤ massOf w S
  occLow : 1098850 ≤ massOf w O
  freeLow : 4000000 ≤ massOf w F + 2000*(24-F.card)+40

namespace Frame
variable {w : GridPt → ℕ} {S F O : Finset GridPt} (c : Frame w S F O)

private theorem omit_bound {U : Finset GridPt} (hu : U ⊆ S) {k l : ℕ} (hk : k ≤ U.card)
    (hl : l ≤ U.card) : ∃ B ⊆ S, B.card+k=S.card ∧
      l*massOf w S ≤ l*massOf w B + k*massOf w U := by
  obtain ⟨B,hb,he,hw⟩ := omit_from w hu hk
  have hm : massOf w B ≤ massOf w S := sum_le_sum_of_subset_of_nonneg hb (by intros;omega)
  refine ⟨B,hb,he,?_⟩
  have h := Nat.mul_le_mul_left (U.card-l) hm
  have hx := congrArg (fun x => x*massOf w S) (Nat.sub_add_cancel hl)
  have hy := congrArg (fun x => x*massOf w B) (Nat.sub_add_cancel hl)
  simp only [Nat.add_mul] at hx hy
  unfold massOf at *
  omega

include c

theorem fs : F ⊆ S := by rw [← c.union];exact subset_union_left
theorem os : O ⊆ S := by rw [← c.union];exact subset_union_right

theorem count : F.card + O.card = 23 := by
  rw [← card_union_of_disjoint c.disj,c.union,c.total]

theorem masses : massOf w F + massOf w O = massOf w S := by
  unfold massOf
  rw [← sum_union c.disj,c.union]

theorem few (hl : 14 ≤ F.card) (hu : F.card ≤ 16) : False := by
  have hc := c.count
  obtain ⟨A,ha,he,hw⟩ := top_subset w (by omega : 13 ≤ F.card)
  obtain ⟨B,hb,hb',hbw⟩ := omit_bound (w:=w) c.os (by omega : 2 ≤ O.card) (by omega : 7 ≤ O.card)
  have hh := c.caps.second A (ha.trans c.fs) B hb he.le (by have := c.total;omega)
  have hlo := hw.trans (Nat.mul_le_mul_right _ hu)
  have hm := c.masses
  have hall := c.allLow
  have hfree := c.freeLow
  unfold massOf at *
  omega

theorem nineteen (ho : O.card = 4) {T : Finset GridPt} (ht : T ⊆ F)
    (htc : T.card ≤ 4) (htw : 991950 ≤ massOf w T) : False := by
  obtain ⟨A,ha,ha',hw⟩ := top_subset w (show min 3 T.card ≤ T.card from min_le_right _ _)
  have hA : 740000 ≤ massOf w A := by
    by_cases h : 3 ≤ T.card
    · rw [min_eq_left h] at hw
      have := hw.trans (Nat.mul_le_mul_right _ htc)
      unfold massOf at *
      omega
    rw [min_eq_right (by omega)] at hw
    have hp : 0 < T.card := card_pos.mpr (ne_empty_iff_nonempty.mp (by
      intro he;rw [he] at htw;simp [massOf] at htw))
    exact (by decide : 740000 ≤ 991950).trans (htw.trans (Nat.le_of_mul_le_mul_left hw hp))
  have hd := c.disj.mono_left (ha.trans ht)
  have hh := c.caps.first (A ∪ O) (union_subset ((ha.trans ht).trans c.fs) c.os)
    (by rw [card_union_of_disjoint hd];omega)
  rw [sum_union hd] at hh
  have hall := c.allLow
  have hocc := c.occLow
  unfold massOf at *
  omega

theorem seventeen (hf : F.card = 17) {T : Finset GridPt} (ht : T ⊆ F)
    (htc : 5 ≤ T.card) (htw : massOf w T ≤ 1000001)
    {p : GridPt} (hp : p ∈ O) (hw : 210000 ≤ w p) : False := by
  have ho : O.card = 6 := by have := c.count;omega
  obtain ⟨A,ha,ha',hA⟩ := omit_bound (w:=w) ht (by omega : 4 ≤ T.card) htc
  have hd : (O.erase p).card = 5 := by rw [card_erase_of_mem hp,ho]
  obtain ⟨B,hb,hb',hB⟩ := omit_bound (w:=w) ((erase_subset p O).trans c.os)
    (by omega : 2 ≤ (O.erase p).card) hd.ge
  have hh := c.caps.second A (ha.trans c.fs) B hb (by omega) (by have := c.total;omega)
  have he := sum_erase_add O w hp
  have hall := c.allLow
  have hfree := c.freeLow
  have hm := c.masses
  unfold massOf at *
  omega

theorem short (ho : O.card = 5) {T : Finset GridPt} (ht : T ⊆ F)
    (htc : T.card ≤ 3) (htw : 980000 ≤ massOf w T) : False := by
  obtain ⟨A,ha,ha',hA⟩ := top_subset w (by omega : 4 ≤ O.card)
  rw [ho] at hA
  have hd := (c.disj.mono_left ht).mono_right ha
  have hh := c.caps.first (T ∪ A) (union_subset (ht.trans c.fs) (ha.trans c.os))
    (by rw [card_union_of_disjoint hd];omega)
  rw [sum_union hd] at hh
  have hall := c.allLow
  have hocc := c.occLow
  unfold massOf at *
  omega

theorem long (hf : F.card = 18) {T : Finset GridPt} (ht : T ⊆ F)
    (htc : 6 ≤ T.card) (htw : massOf w T ≤ 1000001) : False := by
  have ho : O.card = 5 := by have := c.count;omega
  obtain ⟨A,ha,ha',hA⟩ := top_subset w (by omega : 1 ≤ O.card)
  rw [ho] at hA
  obtain ⟨B,hb,hb',hB⟩ := omit_bound (w:=w) (ht.trans c.fs) (by omega : 2 ≤ T.card) htc
  have hd := (c.disj.mono_left (show F \ T ⊆ F from sdiff_subset)).mono_right ha
  have hh := c.caps.second ((F \ T) ∪ A)
    (union_subset (sdiff_subset.trans c.fs) (ha.trans c.os)) B hb
    (by rw [card_union_of_disjoint hd,card_sdiff_of_subset ht];omega) (by have := c.total;omega)
  rw [sum_union hd] at hh
  have he := sum_sdiff (f:=w) ht
  have hall := c.allLow
  have hocc := c.occLow
  have hfree := c.freeLow
  unfold massOf at *
  omega

theorem prominent {U : Finset GridPt} (hu : U ⊆ F) (huc : U.card = 8)
    (huw : 1991950 ≤ massOf w U) {p q : GridPt}
    (hp : p ∈ O) (hq : q ∈ F) (hw : 291000 ≤ w p) (hwq : 249990 ≤ w q) : False := by
  have hn : p ∉ F := fun h => disjoint_left.mp c.disj h hp
  have hne : p ≠ q := fun h => hn (h ▸ hq)
  have hh := c.caps.third {p,q} (insert_subset (c.os hp) (singleton_subset_iff.mpr (c.fs hq)))
    (insert p U) (insert_subset (c.os hp) (hu.trans c.fs))
    (by rw [card_pair hne]) (by rw [card_insert_of_notMem (fun h => hn (hu h)),huc])
  rw [sum_pair hne,sum_insert (fun h => hn (hu h))] at hh
  have hall := c.allLow
  unfold massOf at *
  omega

theorem remaining (hf : F.card = 18) {U V : Finset GridPt}
    (hu : U ⊆ F) (huc : U.card = 8) (huw : 1991950 ≤ massOf w U)
    (hv : V ⊆ O) (hvc : V.card = 3) (hvw : 770000 ≤ massOf w V) : False := by
  have hfc : (F \ U).card = 10 := by rw [card_sdiff_of_subset hu,hf,huc]
  obtain ⟨A,ha,ha',hA⟩ := top_subset w (by omega : 2 ≤ (F \ U).card)
  rw [hfc] at hA
  have had : Disjoint U A := disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp (ha hq)).2 hp
  have hf' := union_subset hu (ha.trans sdiff_subset)
  have hd := c.disj.mono_right hv
  have hh := c.caps.second ((U ∪ A) ∪ V)
    (union_subset (hf'.trans c.fs) (hv.trans c.os)) (F ∪ V) (union_subset c.fs (hv.trans c.os))
    (by rw [card_union_of_disjoint (hd.mono_left hf'),card_union_of_disjoint had];omega)
    (by rw [card_union_of_disjoint hd];omega)
  rw [sum_union (hd.mono_left hf'),sum_union had,sum_union hd] at hh
  have he := sum_sdiff (f:=w) hu
  have hall := c.allLow
  have hfree := c.freeLow
  unfold massOf at *
  omega

end Frame
end Erdos699.Peaks.Eight.Quint.TwentyThree
