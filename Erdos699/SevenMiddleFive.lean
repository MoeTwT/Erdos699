module

public import Erdos699.SevenTightPair
public import Erdos699.SevenJoint
public import Erdos699.SevenJetCaps58
public import Erdos699.SevenCaps
public import Erdos699.SevenRatio012
public import Erdos699.SevenRatioMore
public import Erdos699.SevenRatioGap
public import Erdos699.SevenRatioFinal

/-!
# Lower bounds for the orders (0,2,1) and (2,0,1)

Both orders place the power of five at the middle position. The first
two pair comparisons and the joint comparison give a common lower bound
for the level at two. Four more pair comparisons give a lower bound for
the level at five in the second order.
-/

@[expose] public section
namespace Erdos699.Seven.MiddleFive
open Peaks Peaks.Slots Peaks.CapTree

set_option exponentiation.threshold 7000000
set_option maxHeartbeats 10000000

private def side1832 : TightPair.Row :=
  ⟨⟨5,4,625^71,1533,3242⟩, ⟨3,7,2187^71,1832,3873⟩,
   4375,4374,1,28,43,43,17810,8750,35145*10^125,90037*10^436,27817*10^307,8388608,506,225648⟩

private theorem side1832_ok : side1832.ok := by decide +kernel

private def side1735 : TightPair.Row :=
  ⟨⟨5,4,625^26,1802,396⟩, ⟨3,7,10033*10^66,1735,384⟩,
   4375,4374,1,10,11,16,16185,7383,61071*10^41,4368*10^139,80998*10^92,8388608,1628,1⟩

private theorem side1735_ok : side1735.ok := by decide +kernel

private def joint2085 : DynamicAP.Row :=
  ⟨⟨5,2,25^32,2084,1⟩, ⟨2,3,15803*10^12,1510,1⟩, ⟨3,1,3^18,801,1⟩,
   7,11,25,149,36,99225*10^13,31697*10^65,33448*10^47,6126,1⟩

private theorem joint2085_ok : joint2085.ok := by decide +kernel

private def side2145 : TightPair.Row :=
  ⟨⟨5,4,10049*10^49,1216,315⟩, ⟨3,7,2187^28,2145,547⟩,
   4375,4374,1,9,19,10,18471,12688,63467*10^37,29371*10^142,5192*10^101,16777216,1507,1⟩

private theorem side2145_ok : side2145.ok := by decide +kernel

private def side2076 : TightPair.Row :=
  ⟨⟨5,4,625^22,1319,387⟩, ⟨3,7,2187^29,2076,603⟩,
   4375,4374,1,10,19,12,17936,11303,20014*10^42,18337*10^154,11578*10^108,16777216,1408,1⟩

private theorem side2076_ok : side2076.ok := by decide +kernel

private def side2050 : TightPair.Row :=
  ⟨⟨5,4,625^38,1359,1074⟩, ⟨3,7,2187^48,2050,1612⟩,
   4375,4374,1,17,31,21,17756,10834,42338*10^74,28626*10^262,85006*10^183,8388608,839,1⟩

private theorem side2050_ok : side2050.ok := by decide +kernel

private def side2031 : TightPair.Row :=
  ⟨⟨5,4,625^9,1392,71⟩, ⟨3,7,2187^11,2031,101⟩,
   4375,4374,1,4,7,5,17498,10500,29598*10^14,62282*10^57,26915*10^39,8388608,3634,1⟩

private theorem side2031_ok : side2031.ok := by decide +kernel

private theorem split_two {a b c : ℕ} (hC : c ≤ 2400) (hlb : 1097 ≤ b) (hlc : 1097 ≤ c)
    (hw : 405568 ≤ 95*a + 59*b + 78*c ∨ 405568 ≤ 59*a + 95*b + 78*c)
    (h0 : c ≤ 1094 ∨ b ≤ 2221) (h1 : c ≤ 1273 ∨ b ≤ 2105)
    (h2 : c ≤ 1418 ∨ b ≤ 2011) (h3 : c ≤ 1533 ∨ b ≤ 1832)
    (h4 : c ≤ 1743 ∨ b ≤ 1784) (h5 : c ≤ 1802 ∨ b ≤ 1735)
    (h6 : c ≤ 1873 ∨ b ≤ 1678) (h7 : c ≤ 1916 ∨ b ≤ 1647)
    (h8 : c ≤ 1946 ∨ b ≤ 1573) (h9 : c ≤ 2044 ∨ b ≤ 1538)
    (h10 : c ≤ 2085 ∨ a ≤ 1511 ∨ b ≤ 802) (h11 : c ≤ 2143 ∨ b ≤ 1455)
    (h12 : c ≤ 2241 ∨ b ≤ 1363) (h13 : a ≤ 1427 ∨ c ≤ 2286) :
    1603 ≤ a := by
  by_contra! ha
  have hb := h0.resolve_left (by omega)
  rcases h1 with h | h
  · rcases hw with hw | hw <;> omega
  rcases h2 with h | h
  · rcases hw with hw | hw <;> omega
  rcases h3 with h | h
  · rcases hw with hw | hw <;> omega
  rcases h4 with h | h
  · rcases hw with hw | hw <;> omega
  rcases h5 with h | h
  · rcases hw with hw | hw <;> omega
  rcases h6 with h | h
  · rcases hw with hw | hw <;> omega
  rcases h7 with h | h
  · rcases hw with hw | hw <;> omega
  rcases h8 with h | h
  · rcases hw with hw | hw <;> omega
  rcases h9 with h | h
  · rcases hw with hw | hw <;> omega
  rcases h10 with h | h
  · rcases hw with hw | hw <;> omega
  have ha' := h.resolve_right (by omega)
  rcases h11 with h | h
  · rcases hw with hw | hw <;> omega
  rcases h12 with h | h
  · rcases hw with hw | hw <;> omega
  omega

private theorem split_five {a b c : ℕ} (hA : a ≤ 2400) (hlc : 1097 ≤ c)
    (hw : 405568 ≤ 59*a + 95*b + 78*c)
    (h0 : a ≤ 1729 ∨ b ≤ 1828) (h1 : b ≤ 1768 ∨ a ≤ 2007)
    (h2 : b ≤ 1720 ∨ a ≤ 2086) (h3 : b ≤ 1686 ∨ a ≤ 2176)
    (h4 : b ≤ 1522 ∨ a ≤ 2232) (h5 : b ≤ 2175 ∨ a ≤ 1613)
    (h6 : c ≤ 1094 ∨ b ≤ 2221) (h7 : c ≤ 1216 ∨ b ≤ 2145)
    (h8 : c ≤ 1273 ∨ b ≤ 2105) (h9 : c ≤ 1319 ∨ b ≤ 2076)
    (h10 : c ≤ 1359 ∨ b ≤ 2050) (h11 : c ≤ 1392 ∨ b ≤ 2031)
    (h12 : c ≤ 1418 ∨ b ≤ 2011) :
    1443 ≤ c := by
  by_contra! hc
  rcases h0 with h | h
  · have hb := h6.resolve_left (by omega)
    rcases h7 with h | h
    · omega
    rcases h8 with h | h
    · omega
    rcases h9 with h | h
    · omega
    rcases h10 with h | h
    · omega
    rcases h11 with h | h
    · omega
    omega
  · omega

private theorem row58 {n : ℕ} (hn : 2^524288 ≤ n) (k : ℕ) (hk : k < jetRows58.length) :
    holds (Ten.level n 7) (Ten.edge jetRows58[k]) :=
  Ten.edge_sound (by decide) hn _ (List.all_eq_true.mp jet_rows58_ok _ (List.getElem_mem hk))

theorem two {n : ℕ} (hn : 2^524288 ≤ n) (hj : Joint n)
    (hm : top n 7 5 ∣ n-1) (hs : top n 7 2 * top n 7 3 ∣ n*(n-2))
    (hw : 405568 ≤ 95 * Ten.level n 7 2 + 59 * Ten.level n 7 3 + 78 * Ten.level n 7 5 ∨
          405568 ≤ 59 * Ten.level n 7 2 + 95 * Ten.level n 7 3 + 78 * Ten.level n 7 5) :
    1603 ≤ Ten.level n 7 2 :=
  split_two (Ten.level_max (by decide : 1 ≤ 7) (by omega) 5) hj.2.1 hj.2.2.1 hw
    (row58 hn 22 (by decide)) (row58 hn 23 (by decide)) (cap21 hn)
    (side1832.bound hn side1832_ok) (row58 hn 26 (by decide)) (side1735.bound hn side1735_ok)
    (cap20 hn) (row58 hn 28 (by decide)) (ratio012a hn) (row58 hn 31 (by decide))
    (joint2085.bound hn hm hs joint2085_ok) (row58 hn 33 (by decide))
    (row58 hn 35 (by decide)) (row58 hn 1 (by decide))

theorem five201 {n : ℕ} (hn : 2^524288 ≤ n) (hj : Joint n)
    (hw : 405568 ≤ 59 * Ten.level n 7 2 + 95 * Ten.level n 7 3 + 78 * Ten.level n 7 5) :
    1443 ≤ Ten.level n 7 5 :=
  split_five (Ten.level_max (by decide : 1 ≤ 7) (by omega) 2) hj.2.2.1 hw
    (TightPair.pair23 hn) (ratio32a hn) (ratio_2086_1720 hn)
    (ratio_2176_1686 hn) (ratio_2232_1522 hn) (ratio_1613_2175 hn)
    (row58 hn 22 (by decide)) (side2145.bound hn side2145_ok) (row58 hn 23 (by decide))
    (side2076.bound hn side2076_ok) (side2050.bound hn side2050_ok)
    (side2031.bound hn side2031_ok) (cap21 hn)

end Erdos699.Seven.MiddleFive
