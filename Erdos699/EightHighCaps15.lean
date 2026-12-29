module

public import Erdos699.EightHighCorner

/-! # The possible occupied row orders in degree 15 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Nine
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 60000

theorem Data.degree15 {x m : Quad} (h : Data 15 x m) : HighOrders 15 m := by
  have ha2 : m.a ≤ 2 → 837678 ≤ x.a :=
    h.ca.lower 2 837678 [(1034,150,145136),(727,109,150028),(553,85,153834),(510,80,157000),(451,72,159801),(444,72,162320)] (by decide +kernel)
  have ha3 : m.a ≤ 3 → 771059 ≤ x.a :=
    h.ca.lower 3 771059 [(1039,220,211810),(734,159,216717),(590,130,220458),(519,116,223642),(464,105,226444),(424,97,228939)] (by decide +kernel)
  have ha4 : m.a ≤ 4 → 704324 ≤ x.a :=
    h.ca.lower 4 704324 [(1056,294,278476),(766,217,283382),(634,182,287177),(541,157,290333),(454,133,293106),(423,125,295674)] (by decide +kernel)
  have hb2 : m.b ≤ 2 → 849970 ≤ x.b :=
    h.cb.lower 2 849970 [(1034,150,145136),(727,109,150028)] (by decide +kernel)
  have hb3 : m.b ≤ 3 → 783281 ≤ x.b :=
    h.cb.lower 3 783281 [(1039,220,211810),(734,159,216717)] (by decide +kernel)
  have hb4 : m.b ≤ 4 → 716616 ≤ x.b :=
    h.cb.lower 4 716616 [(1056,294,278476),(766,217,283382)] (by decide +kernel)
  have hb5 : m.b ≤ 5 → 649970 ≤ x.b :=
    h.cb.lower 5 649970 [(994,343,345141),(723,253,350028)] (by decide +kernel)
  have hc2 : m.c ≤ 2 → 854862 ≤ x.c :=
    h.cc.lower 2 854862 [(1034,150,145136)] (by decide +kernel)
  have hc3 : m.c ≤ 3 → 788188 ≤ x.c :=
    h.cc.lower 3 788188 [(1039,220,211810)] (by decide +kernel)
  have hc4 : m.c ≤ 4 → 721522 ≤ x.c :=
    h.cc.lower 4 721522 [(1056,294,278476)] (by decide +kernel)
  have hc5 : m.c ≤ 5 → 654857 ≤ x.c :=
    h.cc.lower 5 654857 [(994,343,345141)] (by decide +kernel)
  have hd2 : m.d ≤ 2 → 846164 ≤ x.d :=
    h.cd.lower 2 846164 [(1034,150,145136),(727,109,150028),(553,85,153834)] (by decide +kernel)
  have hd3 : m.d ≤ 3 → 779540 ≤ x.d :=
    h.cd.lower 3 779540 [(1039,220,211810),(734,159,216717),(590,130,220458)] (by decide +kernel)
  have hd4 : m.d ≤ 4 → 712821 ≤ x.d :=
    h.cd.lower 4 712821 [(1056,294,278476),(766,217,283382),(634,182,287177)] (by decide +kernel)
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
  have e0 : 4 < m.b ∨ 4 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 55 ⟨0,716616,721522,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb4 hq,hc4 hr,Nat.zero_le _⟩
  have e1 : 5 < m.c ∨ 3 < m.d := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 48 ⟨0,0,654857,779540⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc5 hq,hd3 hr⟩
  have e2 : 4 < m.a ∨ 4 < m.b := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 57 ⟨704324,716616,0,0⟩ (by decide +kernel)
      ⟨ha4 hq,hb4 hr,Nat.zero_le _,Nat.zero_le _⟩
  have e3 : 5 < m.b ∨ 3 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 47 ⟨0,649970,788188,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb5 hq,hc3 hr,Nat.zero_le _⟩
  have e4 : 3 < m.c ∨ 4 < m.d := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 27 ⟨0,0,788188,712821⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc3 hq,hd4 hr⟩
  have e5 : 3 < m.b ∨ 5 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 669 ⟨0,783281,654857,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb3 hq,hc5 hr,Nat.zero_le _⟩
  have e6 : 3 < m.a ∨ 4 < m.d := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 16 ⟨771059,0,0,712821⟩ (by decide +kernel)
      ⟨ha3 hq,Nat.zero_le _,Nat.zero_le _,hd4 hr⟩
  have e7 : 3 < m.a ∨ 3 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 2 ⟨771059,0,788188,0⟩ (by decide +kernel)
      ⟨ha3 hq,Nat.zero_le _,hc3 hr,Nat.zero_le _⟩
  have hu := h.cut₁
  have hv := h.cut₂
  clear * - hu hv la lb lc ld e0 e1 e2 e3 e4 e5 e6 e7
  simp only [HighOrders,Quad.LE]
  omega

end Erdos699.Peaks.Eight.Quint.Geo.High
