module

public import Erdos699.EightHighCorner

/-! # The possible occupied row orders in degree 20 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Nine
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 60000

theorem Data.degree20 {x m : Quad} (h : Data 20 x m) : HighOrders 20 m := by
  have ha3 : m.a ≤ 3 → 820218 ≤ x.a :=
    h.ca.lower 3 820218 [(1351,219,162154),(1059,177,167205),(813,139,171058),(729,127,174308),(655,116,177207),(590,106,179780)] (by decide +kernel)
  have ha4 : m.a ≤ 4 → 770214 ≤ x.a :=
    h.ca.lower 4 770214 [(1438,305,212149),(958,208,217193),(792,175,221048),(727,163,224306),(621,141,227166),(553,127,229784)] (by decide +kernel)
  have ha5 : m.a ≤ 5 → 720228 ≤ x.a :=
    h.ca.lower 5 720228 [(1385,363,262145),(1022,273,267192),(823,223,271045),(733,201,274312),(628,174,277182),(565,158,279770)] (by decide +kernel)
  have ha6 : m.a ≤ 6 → 670199 ≤ x.a :=
    h.ca.lower 6 670199 [(1397,436,312148),(1028,326,317189),(835,268,321042),(694,225,324309),(639,209,327184),(546,180,329799)] (by decide +kernel)
  have hb3 : m.b ≤ 3 → 832793 ≤ x.b :=
    h.cb.lower 3 832793 [(1351,219,162154),(1059,177,167205)] (by decide +kernel)
  have hb4 : m.b ≤ 4 → 782805 ≤ x.b :=
    h.cb.lower 4 782805 [(1438,305,212149),(958,208,217193)] (by decide +kernel)
  have hb5 : m.b ≤ 5 → 732806 ≤ x.b :=
    h.cb.lower 5 732806 [(1385,363,262145),(1022,273,267192)] (by decide +kernel)
  have hb6 : m.b ≤ 6 → 682809 ≤ x.b :=
    h.cb.lower 6 682809 [(1397,436,312148),(1028,326,317189)] (by decide +kernel)
  have hc3 : m.c ≤ 3 → 837844 ≤ x.c :=
    h.cc.lower 3 837844 [(1351,219,162154)] (by decide +kernel)
  have hc4 : m.c ≤ 4 → 787849 ≤ x.c :=
    h.cc.lower 4 787849 [(1438,305,212149)] (by decide +kernel)
  have hc5 : m.c ≤ 5 → 737853 ≤ x.c :=
    h.cc.lower 5 737853 [(1385,363,262145)] (by decide +kernel)
  have hc7 : m.c ≤ 7 → 637855 ≤ x.c :=
    h.cc.lower 7 637855 [(1414,512,362143)] (by decide +kernel)
  have hc8 : m.c ≤ 8 → 587853 ≤ x.c :=
    h.cc.lower 8 587853 [(1422,586,412145)] (by decide +kernel)
  have hd2 : m.d ≤ 2 → 878956 ≤ x.d :=
    h.cd.lower 2 878956 [(1454,163,112153),(982,115,117180),(835,101,121042)] (by decide +kernel)
  have hd3 : m.d ≤ 3 → 828940 ≤ x.d :=
    h.cd.lower 3 828940 [(1351,219,162154),(1059,177,167205),(813,139,171058)] (by decide +kernel)
  have hd4 : m.d ≤ 4 → 778950 ≤ x.d :=
    h.cd.lower 4 778950 [(1438,305,212149),(958,208,217193),(792,175,221048)] (by decide +kernel)
  have hd5 : m.d ≤ 5 → 728953 ≤ x.d :=
    h.cd.lower 5 728953 [(1385,363,262145),(1022,273,267192),(823,223,271045)] (by decide +kernel)
  have hd6 : m.d ≤ 6 → 678956 ≤ x.d :=
    h.cd.lower 6 678956 [(1397,436,312148),(1028,326,317189),(835,268,321042)] (by decide +kernel)
  have la : 4 ≤ m.a := by
    by_contra! hm
    have hx : x.a ≤ 800899 := h.hx.1
    have hy := ha3 (by omega)
    omega
  have lb : 4 ≤ m.b := by
    by_contra! hm
    have hx : x.b ≤ 820199 := h.hx.2.1
    have hy := hb3 (by omega)
    omega
  have lc : 4 ≤ m.c := by
    by_contra! hm
    have hx : x.c ≤ 833899 := h.hx.2.2.1
    have hy := hc3 (by omega)
    omega
  have ld : 3 ≤ m.d := by
    by_contra! hm
    have hx : x.d ≤ 844599 := h.hx.2.2.2
    have hy := hd2 (by omega)
    omega
  have e0 : 7 < m.c ∨ 4 < m.d := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 48 ⟨0,0,637855,778950⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc7 hq,hd4 hr⟩
  have e1 : 5 < m.b ∨ 5 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 41 ⟨0,732806,737853,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb5 hq,hc5 hr,Nat.zero_le _⟩
  have e2 : 5 < m.a ∨ 5 < m.b := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 57 ⟨720228,732806,0,0⟩ (by decide +kernel)
      ⟨ha5 hq,hb5 hr,Nat.zero_le _,Nat.zero_le _⟩
  have e3 : 5 < m.c ∨ 5 < m.d := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 130 ⟨0,0,737853,728953⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc5 hq,hd5 hr⟩
  have e4 : 4 < m.b ∨ 7 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 669 ⟨0,782805,637855,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb4 hq,hc7 hr,Nat.zero_le _⟩
  have e5 : 6 < m.b ∨ 4 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 47 ⟨0,682809,787849,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb6 hq,hc4 hr,Nat.zero_le _⟩
  have e6 : 4 < m.a ∨ 5 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 2 ⟨770214,0,737853,0⟩ (by decide +kernel)
      ⟨ha4 hq,Nat.zero_le _,hc5 hr,Nat.zero_le _⟩
  have e7 : 8 < m.c ∨ 3 < m.d := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 83 ⟨0,0,587853,828940⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc8 hq,hd3 hr⟩
  have e8 : 4 < m.a ∨ 6 < m.d := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 58 ⟨770214,0,0,678956⟩ (by decide +kernel)
      ⟨ha4 hq,Nat.zero_le _,Nat.zero_le _,hd6 hr⟩
  have e9 : 6 < m.a ∨ 4 < m.b := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 57 ⟨670199,782805,0,0⟩ (by decide +kernel)
      ⟨ha6 hq,hb4 hr,Nat.zero_le _,Nat.zero_le _⟩
  have hu := h.cut₁
  have hv := h.cut₂
  clear * - hu hv la lb lc ld e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  simp only [HighOrders,Quad.LE]
  omega

end Erdos699.Peaks.Eight.Quint.Geo.High
