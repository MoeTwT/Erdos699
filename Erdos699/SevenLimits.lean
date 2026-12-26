module

public import Erdos699.SevenGap
public import Erdos699.SevenJet102
public import Erdos699.SevenTightRefined
public import Erdos699.SevenDynamicFive
public import Erdos699.SevenMiddleFive
public import Erdos699.SevenFloor120
public import Erdos699.SevenPatterns

/-!
# Lower bounds for the peak powers in the remaining four orders

All three interpolation products apply to every order. Pair comparisons bound
the contribution of the other two peaks when one level is small.
-/

@[expose] public section
namespace Erdos699.Seven
open Peaks Peaks.Slots Peaks.CapTree

set_option exponentiation.threshold 1000000
set_option maxHeartbeats 16000000

private structure PairBounds (a b c : ℕ) : Prop where
  tight : c ≤ 1653 ∨ b ≤ 1803
  cap0 : b ≤ 1828 ∨ a ≤ 1729
  cap1 : b ≤ 1710 ∨ a ≤ 2286
  cap2 : a ≤ 1789 ∨ c ≤ 1780
  cap3 : a ≤ 2011 ∨ c ≤ 1725
  cap6 : a ≤ 2189 ∨ c ≤ 1534
  cap19 : c ≤ 2074 ∨ b ≤ 1508
  cap20 : c ≤ 1873 ∨ b ≤ 1678
  cap21 : c ≤ 1418 ∨ b ≤ 2011
  pair0 : a ≤ 1350 ∨ c ≤ 2352
  pair1 : a ≤ 1427 ∨ c ≤ 2286
  pair3 : a ≤ 1513 ∨ c ≤ 2208
  pair4 : a ≤ 1563 ∨ c ≤ 2165
  pair7 : a ≤ 1648 ∨ c ≤ 2087
  pair8 : a ≤ 1681 ∨ c ≤ 2057
  pair16 : a ≤ 2044 ∨ c ≤ 1695
  pair18 : a ≤ 2095 ∨ c ≤ 1638
  pair20 : a ≤ 2259 ∨ c ≤ 1454
  pair22 : c ≤ 1094 ∨ b ≤ 2221
  pair23 : c ≤ 1273 ∨ b ≤ 2105
  pair24 : c ≤ 1500 ∨ b ≤ 1963
  ratio32a : b ≤ 1768 ∨ a ≤ 2007
  ratio_1613_2175 : b ≤ 2175 ∨ a ≤ 1613
  ratio_2134_1739 : b ≤ 1739 ∨ a ≤ 2134
  ratio_2176_1686 : b ≤ 1686 ∨ a ≤ 2176
  ratio_2232_1522 : b ≤ 1522 ∨ a ≤ 2232

private theorem pair_bounds {n : ℕ} (hn : 2^524288 ≤ n) :
    PairBounds (Ten.level n 7 2) (Ten.level n 7 3) (Ten.level n 7 5) := by
  have he (k : ℕ) (hk : k < jetRows58.length) :
      holds (Ten.level n 7) (Ten.edge jetRows58[k]) :=
    Ten.edge_sound (by decide) hn _ (List.all_eq_true.mp jet_rows58_ok _ (List.getElem_mem hk))
  exact ⟨tightRefined2 hn, (TightPair.pair23 hn).symm, cap1 hn, cap2 hn, cap3 hn,
    cap6 hn, cap19 hn, cap20 hn, cap21 hn,
    he 0 (by decide), he 1 (by decide), he 3 (by decide),
    he 4 (by decide), he 7 (by decide), he 8 (by decide), he 16 (by decide),
    he 18 (by decide), he 20 (by decide), he 22 (by decide), he 23 (by decide),
    he 24 (by decide), ratio32a hn, ratio_1613_2175 hn, ratio_2134_1739 hn,
    ratio_2176_1686 hn, ratio_2232_1522 hn⟩

private theorem lower021 {a b c : ℕ} (h : PairBounds a b c)
    (ha : 1097 ≤ a) (hb : 1097 ≤ b) (hc : 1097 ≤ c)
    (ua : a ≤ 2400) (ub : b ≤ 2400) (uc : c ≤ 2400)
    (ht : 5019 ≤ a+b+c)
    (h₁ : 405568 ≤ 95*a + 59*b + 78*c)
    (h₂ : 160776 ≤ 32*a + 28*b + 34*c)
    (h₃ : 364776 ≤ 75*a + 64*b + 72*c) :
    1250 ≤ b ∧ 1217 ≤ c ∧ 5101 ≤ a+b+c ∧ 2935 ≤ a+c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h.cap2
    have := h.cap3
    have := h.cap6
    have := h.pair3
    have := h.pair7
    have := h.pair18
    have := h.pair20
    omega
  · have := h.cap0
    have := h.ratio32a
    have := h.ratio_2176_1686
    have := h.ratio_2232_1522
    omega
  · have := h.cap2
    have := h.cap6
    have := h.pair1
    have := h.pair20
    omega
  · have := h.cap0
    omega

private theorem lower102 {a b c : ℕ} (h : PairBounds a b c)
    (ha : 1097 ≤ a) (hb : 1097 ≤ b) (hc : 1097 ≤ c)
    (ua : a ≤ 2400) (ub : b ≤ 2400) (uc : c ≤ 2400)
    (ht : 5019 ≤ a+b+c)
    (h₁ : 405568 ≤ 78*a + 95*b + 59*c)
    (h₂ : 160776 ≤ 34*a + 32*b + 28*c)
    (h₃ : 364776 ≤ 72*a + 75*b + 64*c) :
    1559 ≤ a ∧ 1250 ≤ b ∧ 1206 ≤ c ∧ 5101 ≤ a+b+c ∧ 2935 ≤ a+c := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := h.cap19
    have := h.cap20
    have := h.cap21
    have := h.pair0
    have := h.pair22
    have := h.pair23
    have := h.pair24
    have := h.tight
    omega
  · have := h.cap2
    have := h.cap6
    omega
  · have := h.cap0
    have := h.pair22
    have := h.ratio32a
    have := h.ratio_1613_2175
    have := h.ratio_2134_1739
    have := h.ratio_2176_1686
    have := h.ratio_2232_1522
    omega
  · have := h.cap0
    have := h.cap1
    have := h.pair22
    have := h.ratio32a
    omega
  · have := h.cap0
    have := h.pair22
    have := h.pair23
    have := h.ratio_1613_2175
    omega

private theorem lower120 {a b c : ℕ} (h : PairBounds a b c)
    (ha : 1097 ≤ a) (hb : 1097 ≤ b) (hc : 1097 ≤ c)
    (ua : a ≤ 2400) (ub : b ≤ 2400) (uc : c ≤ 2400)
    (ht : 5019 ≤ a+b+c)
    (h₁ : 405568 ≤ 78*a + 59*b + 95*c)
    (h₂ : 160776 ≤ 34*a + 28*b + 32*c)
    (h₃ : 364776 ≤ 72*a + 64*b + 75*c) :
    1250 ≤ b ∧ 1206 ≤ c ∧ 5101 ≤ a+b+c ∧ 2935 ≤ a+c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h.cap2
    have := h.cap6
    have := h.pair1
    have := h.pair4
    have := h.pair8
    have := h.pair16
    have := h.pair20
    omega
  · have := h.cap0
    have := h.cap1
    omega
  · have := h.cap2
    have := h.cap3
    have := h.pair1
    have := h.pair4
    omega
  · have := h.cap20
    omega

private theorem lower201 {a b c : ℕ} (h : PairBounds a b c)
    (ha : 1097 ≤ a) (hb : 1097 ≤ b) (hc : 1097 ≤ c)
    (ua : a ≤ 2400) (ub : b ≤ 2400) (uc : c ≤ 2400)
    (ht : 5019 ≤ a+b+c)
    (h₁ : 405568 ≤ 59*a + 95*b + 78*c)
    (h₂ : 160776 ≤ 28*a + 32*b + 34*c)
    (h₃ : 364776 ≤ 64*a + 75*b + 72*c) :
    1250 ≤ b ∧ 1217 ≤ c ∧ 5101 ≤ a+b+c ∧ 2935 ≤ a+c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h.cap2
    have := h.pair1
    omega
  · have := h.cap0
    have := h.cap1
    have := h.pair22
    have := h.ratio_1613_2175
    omega
  · have := h.cap20
    have := h.cap21
    omega
  · have := h.cap19
    have := h.pair22
    have := h.pair23
    omega

/-- Uniform level bounds, with stronger estimates at 2 and 5 for even rows. -/
def Limits (n : ℕ) : Prop :=
  let a := Ten.level n 7 2
  let b := Ten.level n 7 3
  let c := Ten.level n 7 5
  1534 ≤ a ∧ 1250 ≤ b ∧ 1206 ≤ c ∧ 5101 ≤ a+b+c ∧ 2935 ≤ a+c ∧
    (n % 2 = 0 → 1603 ≤ a ∧ 1217 ≤ c ∧ (a ≤ 1939 ∨ c ≤ 1759)) ∧
    (n % 8 = 2 → 1443 ≤ c) ∧ (n % 25 = 2 → 1559 ≤ a)

theorem limits {n : ℕ} (h : Bad n) : Limits n := by
  have hn := floor_of_bad h
  obtain ⟨j,hij,hj,hbad⟩ := h
  obtain ⟨hp,d2,d3,d5⟩ := pattern hij hj hbad
  have hjoint := joint hn hij hj hbad (tag_shape hp) d2 d3 d5
  have ha := hjoint.1
  have hb := hjoint.2.1
  have hc := hjoint.2.2.1
  have ends : n%25 = 1 → top n 7 2 * top n 7 3 ∣ n*(n-2) := by
    intro h5
    have ht : (n%8 = 0 ∧ n%9 = 2) ∨ (n%8 = 2 ∧ n%9 = 0) := by
      simp only [tags, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
      omega
    apply (show (top n 7 2).Coprime (top n 7 3) from
      (by decide : Nat.Coprime 2 3).pow _ _).mul_dvd_of_dvd_of_dvd
    · rcases ht with ⟨u,_⟩ | ⟨u,_⟩ <;> rw [u] at d2
      · exact dvd_mul_of_dvd_left d2 _
      · exact dvd_mul_of_dvd_right d2 _
    · rcases ht with ⟨_,u⟩ | ⟨_,u⟩ <;> rw [u] at d3
      · exact dvd_mul_of_dvd_right d3 _
      · exact dvd_mul_of_dvd_left d3 _
  have ht := total_level hn hij hj hbad
  have he := pair_bounds hn
  have ua := Ten.level_max (by decide : 1 ≤ 7) (show 7 ≤ n by omega) 2
  have ub := Ten.level_max (by decide : 1 ≤ 7) (show 7 ≤ n by omega) 3
  have uc := Ten.level_max (by decide : 1 ≤ 7) (show 7 ≤ n by omega) 5
  choose raw hu hv using fun p => locate (by decide : 1 ≤ 7) n p
  let pos (p : ℕ) := if p = 2 then n%8 else if p = 3 then n%9 else if p = 5 then n%25 else raw p
  have hs := tag_shape hp
  have hpos (p : ℕ) : pos p < 7 := by
    have small : n%8 < 7 ∧ n%9 < 7 ∧ n%25 < 7 := by
      simpa only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] using
        (show ∀ x ∈ ({n%8,n%9,n%25} : Finset ℕ), x < 7 by rw [hs]; decide)
    unfold pos
    split_ifs <;> first | exact hu p | omega
  have hd (p : ℕ) : top n 7 p ∣ n-pos p := by
    by_cases a : p = 2
    · subst p
      exact d2
    by_cases b : p = 3
    · subst p
      exact d3
    by_cases c : p = 5
    · subst p
      exact d5
    simpa only [pos, ite_eq_right a, ite_eq_right b, ite_eq_right c] using hv p
  obtain ⟨F,hF,hbF,hvF⟩ := poly012 hij hj hbad
  have h₁ := weight_bound_budget (m := m012) (M := 429) (C := 6800) (T := 32)
    hn (by decide +kernel) (by decide) hF hbF (by decide) (by decide) hvF hpos hd
  obtain ⟨G,hG,hbG,hvG⟩ := poly210 hij hj hbad
  have h₂ := weight_bound_wide (m := m210) (M := 175) hn (by decide +kernel)
    (by decide) hG hbG (by decide) hvG hpos hd
  obtain ⟨Z,hZ,hbZ,hvZ⟩ := poly102 hij hj hbad
  have h₃ := weight_bound_wide (m := m102) (M := 388) hn (by decide +kernel)
    (by decide) hZ hbZ (by decide) hvZ hpos hd
  simp only [three_terms, show pos 2 = n%8 by rfl, show pos 3 = n%9 by rfl,
    show pos 5 = n%25 by rfl] at h₁ h₂ h₃
  simp only [tags, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
  unfold Limits
  rcases hp with ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩ <;>
    simp only [x, y, z, m012, m210, m102] at h₁ h₂ h₃
  · rw [z] at d5
    have htwo := MiddleFive.two hn hjoint d5 (ends z) (Or.inl (by omega))
    have hu := DynamicAP.middle_five hn d5 (ends z)
    have := lower021 he ha hb hc ua ub uc ht (by omega) (by omega) (by omega)
    omega
  · have := lower102 he ha hb hc ua ub uc ht (by omega) (by omega) (by omega)
    omega
  · have htwo := lower120Tight hn ub uc (by omega)
    have := lower120 he ha hb hc ua ub uc ht (by omega) (by omega) (by omega)
    omega
  · rw [z] at d5
    have htwo := MiddleFive.two hn hjoint d5 (ends z) (Or.inr (by omega))
    have hu := DynamicAP.middle_five hn d5 (ends z)
    have hf := MiddleFive.five201 hn hjoint (by omega)
    have := lower201 he ha hb hc ua ub uc ht (by omega) (by omega) (by omega)
    omega

end Erdos699.Seven
