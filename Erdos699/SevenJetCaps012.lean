module

public import Erdos699.SevenJetCaps013
public import Erdos699.SevenRatio012
public import Erdos699.SevenAP012
public import Erdos699.SevenJoint
public import Erdos699.SevenSquareBounds
import all Erdos699.SevenWeightCaps

/-!
# The weighted upper bound for offsets (0,1,2)

The joint estimates have three alternatives. Two bounds from the
lower level cutoff start the reduction to two alternatives. The lower
bound for the sum then rules out the third alternative at each step.
The ordinary weighted checker can consequently use these estimates
together with the two square estimates and the ordinary pair bounds.
-/

@[expose] public section
namespace Erdos699.Seven
open Peaks Peaks.Slots Peaks.CapTree

set_option exponentiation.threshold 7000000
set_option maxRecDepth 100000
set_option maxHeartbeats 35000000

private def final25 : Ten.Row :=
  ⟨2, 5, 7, 3, 128, 125, 3, 128, 125, 8, 20, 41, 1087, 191, 454658152540921552709495652354000614265914486661251460170, 840831399081487899899338107051236293343159799916199580486783998773296054395080142510264927816903645259884841151224759116051760174068061582149662739609196906548203, 2037435617774729189231013431578378595590519998899839744261135313420526091924599034042194216958666555087491, 207, 1, 2354, 4, 1339, 2⟩

private def added012 : List Ten.Row := [
  ⟨5, 3, 4, 7, 4375, 4374, 1, 625, 2187, 11, 9, 20, 15907, 6344, 185158519228398464877690615642332933550550891839121, 2745675925665070659477615014914008100078455838799909418870961384987611384520672807784561526625282507020089358833821418995321523007467644478665360458482126, 15911550425973701856351490823411664234879604917133949812172703153313499325560184697867108802860682778493, 471, 1, 2016, 3, 1554, 3⟩,
  ⟨2, 5, 7, 3, 128, 125, 3, 128, 125, 9, 34, 29, 1013, 279, 5787245447610652211856999531482067525708071399473379218362987, 157483568993978561980206050318476333933354174223935598336956619391161727876008869882658782909628220188302535848344376421977141816660297262759692252797891493490099175730305, 30104921839016111145159542903746974516067137417552941859824748230046392359566859342750697572494149376047394618, 210, 1, 1756, 3, 1977, 3⟩,
  final25]

private theorem added012_ok : added012.all Ten.ok = true := by decide +kernel

private def rows012 : List Ten.Row := rows013 ++ added012

private theorem rows012_ok : rows012.all Ten.ok = true := by
  rw [rows012, List.all_append, rows013_ok, added012_ok]
  rfl

private theorem middle_pair {a b c A B C : ℕ}
    (hm : 5019 ≤ a+b+c) (hl : a ≤ 1612 ∨ b ≤ 1718)
    (hr : a ≤ 1804 ∨ b ≤ 1430) (hA : 1612 ≤ A) (hB : 1430 ≤ B)
    (hC : C ≤ 1176) (h : b ≤ B ∨ a ≤ A ∨ c ≤ C) :
    a ≤ A ∨ b ≤ B := by omega

private theorem right_pair {a b c A B C U V : ℕ}
    (hm : 5019 ≤ a+b+c) (ha : a ≤ 2400) (hp : a ≤ U ∨ b ≤ V)
    (hU : U ≤ A) (hV : V+C < 2619) (h : b ≤ B ∨ a ≤ A ∨ c ≤ C) :
    a ≤ A ∨ b ≤ B := by omega

private theorem above_floor {a b c A B C : ℕ}
    (hl : 1097 ≤ c) (hC : C < 1097) (h : b ≤ B ∨ a ≤ A ∨ c ≤ C) :
    a ≤ A ∨ b ≤ B := by omega

private theorem square_pair {a b c A B C : ℕ}
    (hl : 1097 ≤ b) (hB : B < 1097) (h : a ≤ A ∨ b ≤ B ∨ c ≤ C) :
    a ≤ A ∨ c ≤ C := by omega

private theorem cap_first {a b c : ℕ}
    (hm : 5019 ≤ a+b+c) (ha : a ≤ 2400)
    (h1 : a ≤ 2179 ∨ b ≤ 1270) (h2 : a ≤ 2358 ∨ c ≤ 1341) :
    a ≤ 2358 ∨ b ≤ 0 := by omega

private def extra012 : List Edge :=
  jetRatios ++ [
    (2, 1741, 3, 1583), (2, 1743, 3, 1574), (2, 1804, 3, 1430),
    (2, 1612, 3, 1718), (2, 1692, 3, 1663), (2, 1730, 3, 1605),
    (2, 1746, 3, 1572), (2, 1747, 3, 1569), (2, 1748, 3, 1566),
    (2, 1752, 3, 1554), (2, 1763, 3, 1528), (2, 2029, 3, 1400),
    (2, 2088, 3, 1351), (2, 2179, 3, 1270), (2, 1722, 5, 1984),
    (2, 1734, 5, 1982), (5, 1946, 3, 1573), (5, 1889, 3, 1618),
    (2, 2358, 3, 0), (5, 1873, 3, 1678), (5, 1418, 3, 2011),
    (2, 2300, 5, 1422)]

private theorem extra012_ok {n : ℕ} (hn : 2^524288 ≤ n)
    (h2 : top n 7 2 ∣ n) (h3 : top n 7 3 ∣ n-1) (h5 : top n 7 5 ∣ n-2)
    (hjoint : Joint n)
    (hmass : 5019 ≤ Ten.level n 7 2 + Ten.level n 7 3 + Ten.level n 7 5)
    (hmid : n % 9 = 1) :
    ∀ e ∈ extra012, holds (Ten.level n 7) e := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact jet_ratios_ok hn _ h
  obtain ⟨_,hlb,hlc,_,hj,_⟩ := hjoint
  obtain ⟨h0,h1,hc⟩ := hj hmid
  have ha := Ten.level_max (by decide : 1 ≤ 7) (show 7 ≤ n by omega) 2
  have hp := mul_dvd_mul h2 h5
  have ta := AP.joint012a.bound hn h3 hp AP.joint012a_ok
  change Ten.level n 7 3 ≤ 1718 ∨ Ten.level n 7 2 ≤ 1612 ∨ Ten.level n 7 5 ≤ 936 at ta
  have tb := AP.joint012b.bound hn h3 hp AP.joint012b_ok
  change Ten.level n 7 3 ≤ 1663 ∨ Ten.level n 7 2 ≤ 1692 ∨ Ten.level n 7 5 ≤ 983 at tb
  have tc := AP.joint012c.bound hn h3 hp AP.joint012c_ok
  change Ten.level n 7 3 ≤ 1605 ∨ Ten.level n 7 2 ≤ 1730 ∨ Ten.level n 7 5 ≤ 1176 at tc
  have td := AP.joint012d.bound hn h3 hp AP.joint012d_ok
  change Ten.level n 7 3 ≤ 1572 ∨ Ten.level n 7 2 ≤ 1746 ∨ Ten.level n 7 5 ≤ 1152 at td
  have te := AP.joint012e.bound hn h3 hp AP.joint012e_ok
  change Ten.level n 7 3 ≤ 1569 ∨ Ten.level n 7 2 ≤ 1747 ∨ Ten.level n 7 5 ≤ 1150 at te
  have tf := AP.joint012f.bound hn h3 hp AP.joint012f_ok
  change Ten.level n 7 3 ≤ 1566 ∨ Ten.level n 7 2 ≤ 1748 ∨ Ten.level n 7 5 ≤ 1147 at tf
  have tg := AP.joint012g.bound hn h3 hp AP.joint012g_ok
  change Ten.level n 7 3 ≤ 1554 ∨ Ten.level n 7 2 ≤ 1752 ∨ Ten.level n 7 5 ≤ 1139 at tg
  have th := AP.joint012h.bound hn h3 hp AP.joint012h_ok
  change Ten.level n 7 3 ≤ 1528 ∨ Ten.level n 7 2 ≤ 1763 ∨ Ten.level n 7 5 ≤ 1120 at th
  have ti := AP.joint012i.bound hn h3 hp AP.joint012i_ok
  change Ten.level n 7 3 ≤ 1400 ∨ Ten.level n 7 2 ≤ 2029 ∨ Ten.level n 7 5 ≤ 1178 at ti
  have tj := AP.joint012j.bound hn h3 hp AP.joint012j_ok
  change Ten.level n 7 3 ≤ 1351 ∨ Ten.level n 7 2 ≤ 2088 ∨ Ten.level n 7 5 ≤ 1212 at tj
  have tk := AP.joint012k.bound hn h3 hp AP.joint012k_ok
  change Ten.level n 7 3 ≤ 1270 ∨ Ten.level n 7 2 ≤ 2179 ∨ Ten.level n 7 5 ≤ 1266 at tk
  have ea := above_floor hlc (by decide : 936 < 1097) ta
  have eb := above_floor hlc (by decide : 983 < 1097) tb
  have ec := middle_pair hmass ea hc (by decide : 1612 ≤ 1730) (by decide : 1430 ≤ 1605)
    (by decide : 1176 ≤ 1176) tc
  have ed := middle_pair hmass ea hc (by decide : 1612 ≤ 1746) (by decide : 1430 ≤ 1572)
    (by decide : 1152 ≤ 1176) td
  have ee := middle_pair hmass ea hc (by decide : 1612 ≤ 1747) (by decide : 1430 ≤ 1569)
    (by decide : 1150 ≤ 1176) te
  have ef := middle_pair hmass ea hc (by decide : 1612 ≤ 1748) (by decide : 1430 ≤ 1566)
    (by decide : 1147 ≤ 1176) tf
  have eg := middle_pair hmass ea hc (by decide : 1612 ≤ 1752) (by decide : 1430 ≤ 1554)
    (by decide : 1139 ≤ 1176) tg
  have eh := middle_pair hmass ea hc (by decide : 1612 ≤ 1763) (by decide : 1430 ≤ 1528)
    (by decide : 1120 ≤ 1176) th
  have ei := right_pair hmass ha hc (by decide : 1804 ≤ 2029)
    (by decide : 1430+1178 < 2619) ti
  have ej := right_pair hmass ha ei (by decide : 2029 ≤ 2088)
    (by decide : 1400+1212 < 2619) tj
  have ek := right_pair hmass ha ej (by decide : 2088 ≤ 2179)
    (by decide : 1351+1266 < 2619) tk
  have e0 := middle_pair hmass ea hc (by decide : 1612 ≤ 1741)
    (by decide : 1430 ≤ 1583) (by decide : 1159 ≤ 1176)
    (show Ten.level n 7 3 ≤ 1583 ∨ Ten.level n 7 2 ≤ 1741 ∨ Ten.level n 7 5 ≤ 1159 from
      or_left_comm.mp h0)
  have e1 := middle_pair hmass ea hc (by decide : 1612 ≤ 1743)
    (by decide : 1430 ≤ 1574) (by decide : 1153 ≤ 1176)
    (show Ten.level n 7 3 ≤ 1574 ∨ Ten.level n 7 2 ≤ 1743 ∨ Ten.level n 7 5 ≤ 1153 from
      or_left_comm.mp h1)
  have hf : Ten.level n 7 2 ≤ 2358 ∨ Ten.level n 7 5 ≤ 1341 :=
    Ten.edge_sound (by decide : 7 ≤ 34) hn final25
      (List.all_eq_true.mp added012_ok _ (by simp only [added012, List.mem_cons,
        List.not_mem_nil, or_false, or_true]))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact e0
  · exact e1
  · exact hc
  · exact ea
  · exact eb
  · exact ec
  · exact ed
  · exact ee
  · exact ef
  · exact eg
  · exact eh
  · exact ei
  · exact ej
  · exact ek
  · exact square_pair hlb (by decide : 781 < 1097) (square012a hn h2 h3 h5)
  · exact square_pair hlb (by decide : 786 < 1097) (square012b hn h2 h3 h5)
  · exact ratio012a hn
  · exact ratio012b hn
  · exact cap_first hmass ha ek hf
  · exact cap20 hn
  · exact cap21 hn
  · exact second hn

private def w012 : ℕ → ℕ
  | 2 => 95
  | 3 => 78
  | _ => 59

private def tree012 : Tree :=
  (.split 70 (.split 84 (.split 73 (.split 85 (.split 72 (.split 87 (.split 71 (.split 23 (.split 22 .leaf .leaf) (.split 24 (.split 88 .leaf .leaf) (.split 57 .leaf .leaf))) .leaf) .leaf) .leaf) .leaf) (.split 69 (.split 68 .leaf .leaf) (.split 78 .leaf .leaf))) (.split 82 (.split 8 (.split 4 (.split 2 .leaf .leaf) (.split 32 .leaf .leaf)) (.split 52 .leaf (.split 9 .leaf .leaf))) (.split 77 (.split 83 .leaf (.split 75 (.split 74 .leaf .leaf) (.split 76 .leaf .leaf))) (.split 13 (.split 78 (.split 53 .leaf .leaf) (.split 12 .leaf .leaf)) .leaf)))) (.split 15 (.split 7 (.split 1 .leaf .leaf) (.split 14 (.split 13 .leaf .leaf) (.split 38 .leaf .leaf))) (.split 79 (.split 39 .leaf .leaf) (.split 41 (.split 16 .leaf .leaf) (.split 80 (.split 46 .leaf .leaf) (.split 49 (.split 42 .leaf (.split 47 .leaf .leaf)) (.split 81 .leaf (.split 20 .leaf (.split 45 (.split 89 .leaf .leaf) (.split 86 .leaf .leaf))))))))))

private theorem check012 :
    check ((rows012.map Ten.edge ++ extra012).map (scaleEdge w012))
      405550 (starting w012) tree012 = true := by decide +kernel

theorem cap012 {n : ℕ} (hn : 2^524288 ≤ n)
    (h2 : top n 7 2 ∣ n) (h3 : top n 7 3 ∣ n-1) (h5 : top n 7 5 ∣ n-2)
    (hjoint : Joint n)
    (hmass : 5019 ≤ Ten.level n 7 2 + Ten.level n 7 3 + Ten.level n 7 5)
    (hmid : n % 9 = 1) :
    95 * Ten.level n 7 2 + 78 * Ten.level n 7 3 + 59 * Ten.level n 7 5 ≤ 405550 :=
  checked_weight hn w012 rows012_ok (extra012_ok hn h2 h3 h5 hjoint hmass hmid)
    tree012 check012

end Erdos699.Seven
