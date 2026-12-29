module

public import Erdos699.EightHighCorner

/-! # The possible occupied row orders in degree 14 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Nine
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 60000

theorem Data.degree14 {x m : Quad} (h : Data 14 x m) : HighOrders 14 m := by
  have ha2 : m.a ≤ 2 → 828387 ≤ x.a :=
    h.ca.lower 2 828387 [(958,148,154562),(659,105,159439),(546,89,163132),(427,71,166441),(444,75,169077),(385,66,171611)] (by decide +kernel)
  have ha3 : m.a ≤ 3 → 756995 ≤ x.a :=
    h.ca.lower 3 756995 [(987,223,226009),(715,165,230868),(546,128,234561),(463,110,237733),(441,106,240522),(383,93,243003)] (by decide +kernel)
  have ha4 : m.a ≤ 4 → 685530 ≤ x.a :=
    h.ca.lower 4 685530 [(982,292,297424),(642,194,302290),(546,167,305990),(466,144,309164),(417,130,311919),(385,121,314468)] (by decide +kernel)
  have hb2 : m.b ≤ 2 → 840559 ≤ x.b :=
    h.cb.lower 2 840559 [(958,148,154562),(659,105,159439)] (by decide +kernel)
  have hb3 : m.b ≤ 3 → 769130 ≤ x.b :=
    h.cb.lower 3 769130 [(987,223,226009),(715,165,230868)] (by decide +kernel)
  have hb4 : m.b ≤ 4 → 697708 ≤ x.b :=
    h.cb.lower 4 697708 [(982,292,297424),(642,194,302290)] (by decide +kernel)
  have hc2 : m.c ≤ 2 → 845436 ≤ x.c :=
    h.cc.lower 2 845436 [(958,148,154562)] (by decide +kernel)
  have hc3 : m.c ≤ 3 → 773989 ≤ x.c :=
    h.cc.lower 3 773989 [(987,223,226009)] (by decide +kernel)
  have hc5 : m.c ≤ 5 → 631132 ≤ x.c :=
    h.cc.lower 5 631132 [(987,364,368866)] (by decide +kernel)
  have hd1 : m.d ≤ 1 → 908294 ≤ x.d :=
    h.cd.lower 1 908294 [(927,77,83140),(660,58,87985),(546,50,91704)] (by decide +kernel)
  have hd3 : m.d ≤ 3 → 765437 ≤ x.d :=
    h.cd.lower 3 765437 [(987,223,226009),(715,165,230868),(546,128,234561)] (by decide +kernel)
  have hd4 : m.d ≤ 4 → 694008 ≤ x.d :=
    h.cd.lower 4 694008 [(982,292,297424),(642,194,302290),(546,167,305990)] (by decide +kernel)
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
  have ld : 2 ≤ m.d := by
    by_contra! hm
    have hx : x.d ≤ 844599 := h.hx.2.2.2
    have hy := hd1 (by omega)
    omega
  have e0 : 5 < m.c ∨ 3 < m.d := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 48 ⟨0,0,631132,765437⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc5 hq,hd3 hr⟩
  have e1 : 3 < m.b ∨ 5 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 669 ⟨0,769130,631132,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb3 hq,hc5 hr,Nat.zero_le _⟩
  have e2 : 4 < m.b ∨ 3 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 60 ⟨0,697708,773989,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb4 hq,hc3 hr,Nat.zero_le _⟩
  have e3 : 3 < m.a ∨ 4 < m.d := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 16 ⟨756995,0,0,694008⟩ (by decide +kernel)
      ⟨ha3 hq,Nat.zero_le _,Nat.zero_le _,hd4 hr⟩
  have e4 : 3 < m.c ∨ 4 < m.d := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 27 ⟨0,0,773989,694008⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc3 hq,hd4 hr⟩
  have e5 : 4 < m.a ∨ 3 < m.b := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 57 ⟨685530,769130,0,0⟩ (by decide +kernel)
      ⟨ha4 hq,hb3 hr,Nat.zero_le _,Nat.zero_le _⟩
  have e6 : 3 < m.a ∨ 3 < m.c := by
    by_contra! ht
    obtain ⟨hq,hr⟩ := ht
    exact h.exclude 2 ⟨756995,0,773989,0⟩ (by decide +kernel)
      ⟨ha3 hq,Nat.zero_le _,hc3 hr,Nat.zero_le _⟩
  have hu := h.cut₁
  have hv := h.cut₂
  clear * - hu hv la lb lc ld e0 e1 e2 e3 e4 e5 e6
  simp only [HighOrders,Quad.LE]
  omega

end Erdos699.Peaks.Eight.Quint.Geo.High
