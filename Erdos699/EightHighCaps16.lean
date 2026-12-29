module

public import Erdos699.EightHighCorner

/-! # The possible occupied row orders in degree 16 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Nine
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 60000

theorem Data.degree16 {x m : Quad} (h : Data 16 x m) : HighOrders 16 m := by
  have ha2 : m.a ≤ 2 → 845833 ≤ x.a :=
    h.ca.lower 2 845833 [(1067,146,136898),(762,108,141825),(646,94,145620),(565,84,148797),(495,75,151657),(461,71,154165)] (by decide +kernel)
  have ha3 : m.a ≤ 3 → 783323 ≤ x.a :=
    h.ca.lower 3 783323 [(988,197,199464),(803,164,204322),(625,130,208112),(554,117,211318),(472,101,214132),(448,97,216675)] (by decide +kernel)
  have ha4 : m.a ≤ 4 → 720823 ≤ x.a :=
    h.ca.lower 4 720823 [(1077,282,261904),(821,219,266834),(658,178,270624),(570,156,273808),(510,141,276608),(448,125,279175)] (by decide +kernel)
  have ha5 : m.a ≤ 5 → 658323 ≤ x.a :=
    h.ca.lower 5 658323 [(1110,360,324388),(817,269,329340),(762,254,333426),(580,195,336328),(472,160,339132),(448,153,341675)] (by decide +kernel)
  have hb2 : m.b ≤ 2 → 858173 ≤ x.b :=
    h.cb.lower 2 858173 [(1067,146,136898),(762,108,141825)] (by decide +kernel)
  have hb3 : m.b ≤ 3 → 795676 ≤ x.b :=
    h.cb.lower 3 795676 [(988,197,199464),(803,164,204322)] (by decide +kernel)
  have hb4 : m.b ≤ 4 → 733164 ≤ x.b :=
    h.cb.lower 4 733164 [(1077,282,261904),(821,219,266834)] (by decide +kernel)
  have hb5 : m.b ≤ 5 → 670658 ≤ x.b :=
    h.cb.lower 5 670658 [(1110,360,324388),(817,269,329340)] (by decide +kernel)
  have hc2 : m.c ≤ 2 → 863100 ≤ x.c :=
    h.cc.lower 2 863100 [(1067,146,136898)] (by decide +kernel)
  have hc3 : m.c ≤ 3 → 800534 ≤ x.c :=
    h.cc.lower 3 800534 [(988,197,199464)] (by decide +kernel)
  have hc4 : m.c ≤ 4 → 738094 ≤ x.c :=
    h.cc.lower 4 738094 [(1077,282,261904)] (by decide +kernel)
  have hc5 : m.c ≤ 5 → 675610 ≤ x.c :=
    h.cc.lower 5 675610 [(1110,360,324388)] (by decide +kernel)
  have hc6 : m.c ≤ 6 → 613105 ≤ x.c :=
    h.cc.lower 6 613105 [(1078,417,386893)] (by decide +kernel)
  have hd2 : m.d ≤ 2 → 854378 ≤ x.d :=
    h.cd.lower 2 854378 [(1067,146,136898),(762,108,141825),(646,94,145620)] (by decide +kernel)
  have hd3 : m.d ≤ 3 → 791886 ≤ x.d :=
    h.cd.lower 3 791886 [(988,197,199464),(803,164,204322),(625,130,208112)] (by decide +kernel)
  have hd4 : m.d ≤ 4 → 729374 ≤ x.d :=
    h.cd.lower 4 729374 [(1077,282,261904),(821,219,266834),(658,178,270624)] (by decide +kernel)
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
    exact h.exclude 41 ⟨0,733164,738094,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb4 hq,hc4 hr,Nat.zero_le _⟩
  have e1 : 6 < m.c ∨ 3 < m.d := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 48 ⟨0,0,613105,791886⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc6 hq,hd3 hr⟩
  have e2 : 4 < m.c ∨ 4 < m.d := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 130 ⟨0,0,738094,729374⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc4 hq,hd4 hr⟩
  have e3 : 4 < m.a ∨ 4 < m.b := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 57 ⟨720823,733164,0,0⟩ (by decide +kernel)
      ⟨ha4 hq,hb4 hr,Nat.zero_le _,Nat.zero_le _⟩
  have e4 : 5 < m.b ∨ 3 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 43 ⟨0,670658,800534,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb5 hq,hc3 hr,Nat.zero_le _⟩
  have e5 : 3 < m.b ∨ 5 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 633 ⟨0,795676,675610,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb3 hq,hc5 hr,Nat.zero_le _⟩
  have e6 : 3 < m.a ∨ 4 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 2 ⟨783323,0,738094,0⟩ (by decide +kernel)
      ⟨ha3 hq,Nat.zero_le _,hc4 hr,Nat.zero_le _⟩
  have e7 : 4 < m.a ∨ 3 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 25 ⟨720823,0,800534,0⟩ (by decide +kernel)
      ⟨ha4 hq,Nat.zero_le _,hc3 hr,Nat.zero_le _⟩
  have e8 : 5 < m.a ∨ 3 < m.b := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 449 ⟨658323,795676,0,0⟩ (by decide +kernel)
      ⟨ha5 hq,hb3 hr,Nat.zero_le _,Nat.zero_le _⟩
  have e9 : 3 < m.a ∨ 4 < m.d := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 16 ⟨783323,0,0,729374⟩ (by decide +kernel)
      ⟨ha3 hq,Nat.zero_le _,Nat.zero_le _,hd4 hr⟩
  have e10 : 3 < m.b ∨ 6 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.corner (le_trans (by decide : 772367 ≤ 795676) (hb3 hq))
      (le_trans (by decide : 613105 ≤ 613105) (hc6 hr))
  have hu := h.cut₁
  have hv := h.cut₂
  clear * - hu hv la lb lc ld e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  simp only [HighOrders,Quad.LE]
  omega

end Erdos699.Peaks.Eight.Quint.Geo.High
