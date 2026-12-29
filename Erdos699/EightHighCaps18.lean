module

public import Erdos699.EightHighCorner

/-! # The possible occupied row orders in degree 18 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Nine
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 60000

theorem Data.degree18 {x m : Quad} (h : Data 18 x m) : HighOrders 18 m := by
  have ha3 : m.a ≤ 3 → 803819 ≤ x.a :=
    h.ca.lower 3 803819 [(1293,231,178709),(904,166,183706),(731,137,187511),(619,118,190744),(584,113,193614),(505,99,196179)] (by decide +kernel)
  have ha4 : m.a ≤ 4 → 748127 ≤ x.a :=
    h.ca.lower 4 748127 [(1234,289,234255),(924,221,239254),(712,173,243076),(662,163,246330),(530,132,249189),(572,144,251871)] (by decide +kernel)
  have ha5 : m.a ≤ 5 → 692637 ≤ x.a :=
    h.ca.lower 5 692637 [(1270,368,289819),(889,262,294792),(757,226,298640),(633,191,301849),(568,173,304701),(485,149,307361)] (by decide +kernel)
  have ha6 : m.a ≤ 6 → 637132 ≤ x.a :=
    h.ca.lower 6 637132 [(1280,442,345368),(905,317,350354),(723,256,354178),(666,238,357463),(572,206,360263),(499,181,362866)] (by decide +kernel)
  have hb2 : m.b ≤ 2 → 871860 ≤ x.b :=
    h.cb.lower 2 871860 [(1243,153,123146),(859,110,128138)] (by decide +kernel)
  have hb3 : m.b ≤ 3 → 816292 ≤ x.b :=
    h.cb.lower 3 816292 [(1293,231,178709),(904,166,183706)] (by decide +kernel)
  have hb4 : m.b ≤ 4 → 760744 ≤ x.b :=
    h.cb.lower 4 760744 [(1234,289,234255),(924,221,239254)] (by decide +kernel)
  have hb5 : m.b ≤ 5 → 705206 ≤ x.b :=
    h.cb.lower 5 705206 [(1270,368,289819),(889,262,294792)] (by decide +kernel)
  have hb6 : m.b ≤ 6 → 649644 ≤ x.b :=
    h.cb.lower 6 649644 [(1280,442,345368),(905,317,350354)] (by decide +kernel)
  have hc2 : m.c ≤ 2 → 876852 ≤ x.c :=
    h.cc.lower 2 876852 [(1243,153,123146)] (by decide +kernel)
  have hc3 : m.c ≤ 3 → 821289 ≤ x.c :=
    h.cc.lower 3 821289 [(1293,231,178709)] (by decide +kernel)
  have hc4 : m.c ≤ 4 → 765743 ≤ x.c :=
    h.cc.lower 4 765743 [(1234,289,234255)] (by decide +kernel)
  have hc6 : m.c ≤ 6 → 654630 ≤ x.c :=
    h.cc.lower 6 654630 [(1280,442,345368)] (by decide +kernel)
  have hc7 : m.c ≤ 7 → 599051 ≤ x.c :=
    h.cc.lower 7 599051 [(1342,538,400947)] (by decide +kernel)
  have hd2 : m.d ≤ 2 → 868033 ≤ x.d :=
    h.cd.lower 2 868033 [(1243,153,123146),(859,110,128138),(728,96,131965)] (by decide +kernel)
  have hd3 : m.d ≤ 3 → 812487 ≤ x.d :=
    h.cd.lower 3 812487 [(1293,231,178709),(904,166,183706),(731,137,187511)] (by decide +kernel)
  have hd4 : m.d ≤ 4 → 756922 ≤ x.d :=
    h.cd.lower 4 756922 [(1234,289,234255),(924,221,239254),(712,173,243076)] (by decide +kernel)
  have hd5 : m.d ≤ 5 → 701358 ≤ x.d :=
    h.cd.lower 5 701358 [(1270,368,289819),(889,262,294792),(757,226,298640)] (by decide +kernel)
  have la : 4 ≤ m.a := by
    by_contra! hm
    have hx : x.a ≤ 800899 := h.hx.1
    have hy := ha3 (by omega)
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
  have e0 : 4 < m.b ∨ 6 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 669 ⟨0,760744,654630,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb4 hq,hc6 hr,Nat.zero_le _⟩
  have e1 : 4 < m.c ∨ 5 < m.d := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 694 ⟨0,0,765743,701358⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc4 hq,hd5 hr⟩
  have e2 : 6 < m.c ∨ 4 < m.d := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 48 ⟨0,0,654630,756922⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc6 hq,hd4 hr⟩
  have e3 : 5 < m.b ∨ 4 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 60 ⟨0,705206,765743,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb5 hq,hc4 hr,Nat.zero_le _⟩
  have e4 : 5 < m.a ∨ 4 < m.b := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 57 ⟨692637,760744,0,0⟩ (by decide +kernel)
      ⟨ha5 hq,hb4 hr,Nat.zero_le _,Nat.zero_le _⟩
  have e5 : 6 < m.b ∨ 3 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 42 ⟨0,649644,821289,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb6 hq,hc3 hr,Nat.zero_le _⟩
  have e6 : 3 < m.b ∨ 7 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 30 ⟨0,816292,599051,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb3 hq,hc7 hr,Nat.zero_le _⟩
  have e7 : 7 < m.c ∨ 3 < m.d := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 83 ⟨0,0,599051,812487⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc7 hq,hd3 hr⟩
  have e8 : 4 < m.a ∨ 4 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 11 ⟨748127,0,765743,0⟩ (by decide +kernel)
      ⟨ha4 hq,Nat.zero_le _,hc4 hr,Nat.zero_le _⟩
  have e9 : 4 < m.a ∨ 5 < m.d := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 16 ⟨748127,0,0,701358⟩ (by decide +kernel)
      ⟨ha4 hq,Nat.zero_le _,Nat.zero_le _,hd5 hr⟩
  have e10 : 6 < m.a ∨ 3 < m.b ∨ 3 < m.d := by
    by_contra! ht
    obtain ⟨h0,h1,h3⟩ := ht
    exact h.exclude 160 ⟨637132,816292,0,812487⟩ (by decide +kernel)
      ⟨ha6 h0,hb3 h1,Nat.zero_le _,hd3 h3⟩
  have hu := h.cut₁
  have hv := h.cut₂
  clear * - hu hv la lb lc ld e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  simp only [HighOrders,Quad.LE]
  omega

end Erdos699.Peaks.Eight.Quint.Geo.High
