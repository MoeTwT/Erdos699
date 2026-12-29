module

public import Erdos699.EightHighCorner

/-! # The possible occupied row orders in degree 19 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Nine
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 60000

theorem Data.degree19 {x m : Quad} (h : Data 19 x m) : HighOrders 19 m := by
  have ha3 : m.a ≤ 3 → 812376 ≤ x.a :=
    h.ca.lower 3 812376 [(1324,225,169993),(949,166,174995),(772,138,178848),(725,132,182166),(568,105,184983),(576,108,187622)] (by decide +kernel)
  have ha4 : m.a ≤ 4 → 759799 ≤ x.a :=
    h.ca.lower 4 759799 [(1442,321,222657),(958,218,227631),(752,174,231477),(635,149,234756),(598,142,237576),(554,133,240199)] (by decide +kernel)
  have ha5 : m.a ≤ 5 → 707183 ≤ x.a :=
    h.ca.lower 5 707183 [(1359,374,275254),(985,276,280275),(757,215,284109),(651,187,287358),(586,170,290222),(533,156,292815)] (by decide +kernel)
  have hb3 : m.b ≤ 3 → 825003 ≤ x.b :=
    h.cb.lower 3 825003 [(1324,225,169993),(949,166,174995)] (by decide +kernel)
  have hb4 : m.b ≤ 4 → 772367 ≤ x.b :=
    h.cb.lower 4 772367 [(1442,321,222657),(958,218,227631)] (by decide +kernel)
  have hb5 : m.b ≤ 5 → 719723 ≤ x.b :=
    h.cb.lower 5 719723 [(1359,374,275254),(985,276,280275)] (by decide +kernel)
  have hb6 : m.b ≤ 6 → 666980 ≤ x.b :=
    h.cb.lower 6 666980 [(1333,437,327885),(835,278,333018)] (by decide +kernel)
  have hc2 : m.c ≤ 2 → 882620 ≤ x.c :=
    h.cc.lower 2 882620 [(1270,149,117378)] (by decide +kernel)
  have hc3 : m.c ≤ 3 → 830005 ≤ x.c :=
    h.cc.lower 3 830005 [(1324,225,169993)] (by decide +kernel)
  have hc4 : m.c ≤ 4 → 777341 ≤ x.c :=
    h.cc.lower 4 777341 [(1442,321,222657)] (by decide +kernel)
  have hc5 : m.c ≤ 5 → 724744 ≤ x.c :=
    h.cc.lower 5 724744 [(1359,374,275254)] (by decide +kernel)
  have hc6 : m.c ≤ 6 → 672113 ≤ x.c :=
    h.cc.lower 6 672113 [(1333,437,327885)] (by decide +kernel)
  have hc7 : m.c ≤ 7 → 619487 ≤ x.c :=
    h.cc.lower 7 619487 [(1351,514,380511)] (by decide +kernel)
  have hd2 : m.d ≤ 2 → 873781 ≤ x.d :=
    h.cd.lower 2 873781 [(1270,149,117378),(924,113,122371),(777,98,126217)] (by decide +kernel)
  have hd4 : m.d ≤ 4 → 768521 ≤ x.d :=
    h.cd.lower 4 768521 [(1442,321,222657),(958,218,227631),(752,174,231477)] (by decide +kernel)
  have hd5 : m.d ≤ 5 → 715889 ≤ x.d :=
    h.cd.lower 5 715889 [(1359,374,275254),(985,276,280275),(757,215,284109)] (by decide +kernel)
  have hd6 : m.d ≤ 6 → 663239 ≤ x.d :=
    h.cd.lower 6 663239 [(1333,437,327885),(835,278,333018),(799,269,336759)] (by decide +kernel)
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
  have e0 : 7 < m.c ∨ 4 < m.d := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 48 ⟨0,0,619487,768521⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc7 hq,hd4 hr⟩
  have e1 : 6 < m.b ∨ 4 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 47 ⟨0,666980,777341,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb6 hq,hc4 hr,Nat.zero_le _⟩
  have e2 : 5 < m.b ∨ 5 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 55 ⟨0,719723,724744,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb5 hq,hc5 hr,Nat.zero_le _⟩
  have e3 : 3 < m.c ∨ 6 < m.d := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 22 ⟨0,0,830005,663239⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc3 hq,hd6 hr⟩
  have e4 : 5 < m.a ∨ 5 < m.b := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 57 ⟨707183,719723,0,0⟩ (by decide +kernel)
      ⟨ha5 hq,hb5 hr,Nat.zero_le _,Nat.zero_le _⟩
  have e5 : 4 < m.a ∨ 4 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 2 ⟨759799,0,777341,0⟩ (by decide +kernel)
      ⟨ha4 hq,Nat.zero_le _,hc4 hr,Nat.zero_le _⟩
  have e6 : 4 < m.b ∨ 6 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 633 ⟨0,772367,672113,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb4 hq,hc6 hr,Nat.zero_le _⟩
  have e7 : 4 < m.c ∨ 5 < m.d := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 27 ⟨0,0,777341,715889⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc4 hq,hd5 hr⟩
  have e8 : 4 < m.a ∨ 5 < m.d := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 16 ⟨759799,0,0,715889⟩ (by decide +kernel)
      ⟨ha4 hq,Nat.zero_le _,Nat.zero_le _,hd5 hr⟩
  have e9 : 5 < m.a ∨ 3 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 33 ⟨707183,0,830005,0⟩ (by decide +kernel)
      ⟨ha5 hq,Nat.zero_le _,hc3 hr,Nat.zero_le _⟩
  have e10 : 4 < m.b ∨ 7 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.corner (le_trans (by decide : 772367 ≤ 772367) (hb4 hq))
      (le_trans (by decide : 613105 ≤ 619487) (hc7 hr))
  have hu := h.cut₁
  have hv := h.cut₂
  clear * - hu hv la lb lc ld e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  simp only [HighOrders,Quad.LE]
  omega

end Erdos699.Peaks.Eight.Quint.Geo.High
