module

public import Erdos699.EightHighCorner

/-! # The possible occupied row orders in degree 17 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Nine
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 60000

theorem Data.degree17 {x m : Quad} (h : Data 17 x m) : HighOrders 17 m := by
  have ha2 : m.a ≤ 2 → 852978 ≤ x.a :=
    h.ca.lower 2 852978 [(1181,153,129611),(803,108,134583),(687,95,138385),(544,77,141673),(568,82,144490),(463,68,147020)] (by decide +kernel)
  have ha3 : m.a ≤ 3 → 794155 ≤ x.a :=
    h.ca.lower 3 794155 [(1205,227,188440),(838,162,193401),(690,136,197203),(619,124,200437),(512,104,203262),(457,94,205843)] (by decide +kernel)
  have ha4 : m.a ≤ 4 → 735331 ≤ x.a :=
    h.ca.lower 4 735331 [(1161,287,247261),(821,207,252217),(676,173,256021),(575,149,259253),(523,137,262085),(465,123,264667)] (by decide +kernel)
  have ha5 : m.a ≤ 5 → 676507 ≤ x.a :=
    h.ca.lower 5 676507 [(1160,355,306095),(820,255,311061),(664,209,314865),(585,186,318069),(530,170,320887),(467,151,323491)] (by decide +kernel)
  have hb2 : m.b ≤ 2 → 865415 ≤ x.b :=
    h.cb.lower 2 865415 [(1181,153,129611),(803,108,134583)] (by decide +kernel)
  have hb3 : m.b ≤ 3 → 806597 ≤ x.b :=
    h.cb.lower 3 806597 [(1205,227,188440),(838,162,193401)] (by decide +kernel)
  have hb4 : m.b ≤ 4 → 747781 ≤ x.b :=
    h.cb.lower 4 747781 [(1161,287,247261),(821,207,252217)] (by decide +kernel)
  have hb5 : m.b ≤ 5 → 688937 ≤ x.b :=
    h.cb.lower 5 688937 [(1160,355,306095),(820,255,311061)] (by decide +kernel)
  have hc2 : m.c ≤ 2 → 870387 ≤ x.c :=
    h.cc.lower 2 870387 [(1181,153,129611)] (by decide +kernel)
  have hc3 : m.c ≤ 3 → 811558 ≤ x.c :=
    h.cc.lower 3 811558 [(1205,227,188440)] (by decide +kernel)
  have hc4 : m.c ≤ 4 → 752737 ≤ x.c :=
    h.cc.lower 4 752737 [(1161,287,247261)] (by decide +kernel)
  have hc5 : m.c ≤ 5 → 693903 ≤ x.c :=
    h.cc.lower 5 693903 [(1160,355,306095)] (by decide +kernel)
  have hc6 : m.c ≤ 6 → 635085 ≤ x.c :=
    h.cc.lower 6 635085 [(1195,436,364913)] (by decide +kernel)
  have hd2 : m.d ≤ 2 → 861613 ≤ x.d :=
    h.cd.lower 2 861613 [(1181,153,129611),(803,108,134583),(687,95,138385)] (by decide +kernel)
  have hd4 : m.d ≤ 4 → 743977 ≤ x.d :=
    h.cd.lower 4 743977 [(1161,287,247261),(821,207,252217),(676,173,256021)] (by decide +kernel)
  have hd5 : m.d ≤ 5 → 685133 ≤ x.d :=
    h.cd.lower 5 685133 [(1160,355,306095),(820,255,311061),(664,209,314865)] (by decide +kernel)
  have la : 3 ≤ m.a := by
    by_contra! hm
    have hx : x.a ≤ 800899 := h.hx.1
    have hy := ha2 (by omega)
    omega
  have lb : 3 ≤ m.b := by
    by_contra! hm
    have hx : x.b ≤ 820199 := h.hx.2.1
    have hy := hb2 (by omega)
    omega
  have lc : 3 ≤ m.c := by
    by_contra! hm
    have hx : x.c ≤ 833899 := h.hx.2.2.1
    have hy := hc2 (by omega)
    omega
  have ld : 3 ≤ m.d := by
    by_contra! hm
    have hx : x.d ≤ 844599 := h.hx.2.2.2
    have hy := hd2 (by omega)
    omega
  have e0 : 4 < m.b ∨ 5 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 41 ⟨0,747781,693903,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb4 hq,hc5 hr,Nat.zero_le _⟩
  have e1 : 6 < m.c ∨ 4 < m.d := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 48 ⟨0,0,635085,743977⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc6 hq,hd4 hr⟩
  have e2 : 4 < m.a ∨ 5 < m.d := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 705 ⟨735331,0,0,685133⟩ (by decide +kernel)
      ⟨ha4 hq,Nat.zero_le _,Nat.zero_le _,hd5 hr⟩
  have e3 : 5 < m.b ∨ 3 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 43 ⟨0,688937,811558,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb5 hq,hc3 hr,Nat.zero_le _⟩
  have e4 : 5 < m.a ∨ 4 < m.b := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 57 ⟨676507,747781,0,0⟩ (by decide +kernel)
      ⟨ha5 hq,hb4 hr,Nat.zero_le _,Nat.zero_le _⟩
  have e5 : 3 < m.a ∨ 4 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 2 ⟨794155,0,752737,0⟩ (by decide +kernel)
      ⟨ha3 hq,Nat.zero_le _,hc4 hr,Nat.zero_le _⟩
  have e6 : 3 < m.c ∨ 5 < m.d := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 28 ⟨0,0,811558,685133⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc3 hq,hd5 hr⟩
  have e7 : 4 < m.a ∨ 3 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 11 ⟨735331,0,811558,0⟩ (by decide +kernel)
      ⟨ha4 hq,Nat.zero_le _,hc3 hr,Nat.zero_le _⟩
  have e8 : 3 < m.b ∨ 6 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 30 ⟨0,806597,635085,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb3 hq,hc6 hr,Nat.zero_le _⟩
  have hu := h.cut₁
  have hv := h.cut₂
  clear * - hu hv la lb lc ld e0 e1 e2 e3 e4 e5 e6 e7 e8
  simp only [HighOrders,Quad.LE]
  omega

end Erdos699.Peaks.Eight.Quint.Geo.High
