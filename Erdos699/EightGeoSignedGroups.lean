module

public import Erdos699.EightGeoSignedPicks
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Splitting twenty-four marks into the free and occupied rows

The total scores rule out at most seventeen free marks. A short row, a
long row, or twenty free marks each gives a more favorable distribution
of the interpolation conditions.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFour.Split
open Finset TwentyThree
set_option Elab.async false
set_option maxHeartbeats 2500000

variable {w : GridPt → ℕ} {F O T U V : Finset GridPt} (a : Split w F O)
include a

theorem few (h : F.card ≤ 16) : False := by
  have hn := a.total
  have hp := (Pick.flat w 4 (rfl : F.card = F.card)).join
    (Pick.flat w 2 (rfl : O.card = O.card)) a.apart
  have hx := a.cap 18 (by decide) hp (by change F.card*10+O.card*3 ≤ 188; omega)
  have hf := a.freeLow
  have ho := a.occLow
  clear * - h hx hf ho
  omega

theorem seventeen (h : F.card = 17) : False := by
  have hO : O.card = 7 := by have := a.total; omega
  obtain ⟨z,hz,hw⟩ := Pick.raise w 3 16 h (by decide)
  have hx := a.cap 19 (by decide) (hz.join (Pick.flat w 3 hO) a.apart) (by decide)
  have hf := a.freeLow
  have ho := a.occLow
  clear * - h hx hw hf ho
  omega

theorem short (hl : 18 ≤ F.card) (hu : F.card ≤ 20)
    (ht : T ⊆ F) (hc : T.card ≤ 3) (hw : 983990 ≤ massOf w T) : False := by
  obtain ⟨A,ha,hb,he⟩ := exists_subsuperset_card_eq ht hc (by omega)
  have hw' : 983990 ≤ massOf w A :=
    hw.trans (sum_le_sum_of_subset_of_nonneg ha (by intros;omega))
  have hs : massOf w (F \ A) + massOf w A = massOf w F := sum_sdiff hb
  have hn := a.total
  have hf := a.freeLow
  have ho := a.occLow
  rcases (show F.card = 18 ∨ F.card = 19 ∨ F.card = 20 by omega) with h|h|h
  · have hO : O.card = 6 := by omega
    have hR : (F \ A).card = 15 := by rw [card_sdiff_of_subset hb];omega
    obtain ⟨z,hz,hz'⟩ := Pick.raise w 3 10 hR (by decide)
    have hp := (Pick.flat w 6 he).fill hz hb
    have hx := a.cap 20 (by decide) (hp.join (Pick.flat w 3 hO) a.apart) (by decide)
    clear * - h hx hs hw' hf ho hz'
    omega
  · have hO : O.card = 5 := by omega
    have hR : (F \ A).card = 16 := by rw [card_sdiff_of_subset hb];omega
    obtain ⟨z,hz,hz'⟩ := Pick.raise w 3 5 hR (by decide)
    have hp := (Pick.flat w 6 he).fill hz hb
    have hx := a.cap 20 (by decide) (hp.join (Pick.flat w 4 hO) a.apart) (by decide)
    clear * - h hx hs hw' hf ho hz'
    omega
  · have hO : O.card = 4 := by omega
    have hR : (F \ A).card = 17 := by rw [card_sdiff_of_subset hb];omega
    obtain ⟨z,hz,hz'⟩ := Pick.raise w 3 0 hR (by decide)
    have hp := (Pick.flat w 5 he).fill hz hb
    have hx := a.cap 19 (by decide) (hp.join (Pick.flat w 5 hO) a.apart) (by decide)
    clear * - h hx hs hw' hf ho hz'
    omega

theorem twenty (h : F.card = 20) (ht : T ⊆ F) (hc : T.card = 4)
    (hw : 999990 ≤ massOf w T) : False := by
  have hO : O.card = 4 := by have := a.total;omega
  have hR : (F \ T).card = 16 := by rw [card_sdiff_of_subset ht];omega
  obtain ⟨z,hz,hz'⟩ := Pick.raise w 3 3 hR (by decide)
  have hp := (Pick.flat w 5 hc).fill hz ht
  have hx := a.cap 20 (by decide) (hp.join (Pick.flat w 5 hO) a.apart) (by decide)
  have hs : massOf w (F \ T) + massOf w T = massOf w F := sum_sdiff ht
  have hf := a.freeLow
  have ho := a.occLow
  clear * - h hx hs hw hf ho hz'
  omega

theorem long18 (h : F.card = 18) (ht : T ⊆ F) (hc : 6 ≤ T.card)
    (hw : massOf w T ≤ 1000001) : False := by
  obtain ⟨A,ha,he⟩ := exists_subset_card_eq hc
  have hw' : massOf w A ≤ 1000001 :=
    (sum_le_sum_of_subset_of_nonneg ha (by intros;omega)).trans hw
  have hb := ha.trans ht
  have hO : O.card = 6 := by have := a.total;omega
  have hR : (F \ A).card = 12 := by rw [card_sdiff_of_subset hb];omega
  obtain ⟨x,hx,hx'⟩ := Pick.raise w 2 5 he (by decide)
  obtain ⟨z,hz,hz'⟩ := Pick.raise w 4 8 hR (by decide)
  have hp := hx.fill hz hb
  have hk := a.cap 20 (by decide) (hp.join (Pick.flat w 3 hO) a.apart) (by decide)
  have hs : massOf w (F \ A) + massOf w A = massOf w F := sum_sdiff hb
  have hf := a.freeLow
  have ho := a.occLow
  clear * - h hk hs hw' hf ho hx' hz'
  omega

theorem long19 (h : F.card = 19) (ht : T ⊆ F) (hc : 6 ≤ T.card)
    (hw : massOf w T ≤ 1000001)
    (hu : U ⊆ F) (hu' : U.card = 4) (hu'' : 999990 ≤ massOf w U)
    (hv : V ⊆ F) (hv' : V.card = 4) (hv'' : 991990 ≤ massOf w V)
    (huv : Disjoint U V) (hut : Disjoint U T) (hvt : Disjoint V T) : False := by
  obtain ⟨A,ha,he⟩ := exists_subset_card_eq hc
  have hw' : massOf w A ≤ 1000001 :=
    (sum_le_sum_of_subset_of_nonneg ha (by intros;omega)).trans hw
  have hd : Disjoint (U ∪ V) A :=
    (disjoint_union_left.mpr ⟨hut,hvt⟩).mono_right ha
  have hb : U ∪ V ∪ A ⊆ F := union_subset (union_subset hu hv) (ha.trans ht)
  have hO : O.card = 5 := by have := a.total;omega
  have hR : (F \ (U ∪ V ∪ A)).card = 5 := by
    rw [card_sdiff_of_subset hb,card_union_of_disjoint hd,card_union_of_disjoint huv]
    omega
  obtain ⟨x,hx,hx'⟩ := Pick.raise w 4 1 hv' (by decide)
  obtain ⟨z,hz,hz'⟩ := Pick.raise w 3 2 hR (by decide)
  have hp := (((Pick.flat w 5 hu').join hx huv).join (Pick.flat w 3 he) hd).fill hz hb
  have hk := a.cap 20 (by decide) (hp.join (Pick.flat w 4 hO) a.apart) (by decide)
  have hs : massOf w (F \ (U ∪ V ∪ A)) + (massOf w U + massOf w V + massOf w A) =
      massOf w F := by
    unfold massOf
    rw [← sum_union huv,← sum_union hd,sum_sdiff hb]
  have hf := a.freeLow
  have ho := a.occLow
  clear * - h hk hs hu'' hv'' hw' hf ho hx' hz'
  omega

end Erdos699.Peaks.Eight.Quint.TwentyFour.Split
