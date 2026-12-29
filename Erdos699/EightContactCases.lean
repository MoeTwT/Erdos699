module

public import Erdos699.EightContactData

/-!
# Integer orders compatible with the two intersection bounds in placement 5102

Each forbidden pair follows from contact at the two stated rows and a
capped inequality in the existing joint table.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.ContactData
open Nine

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 60000

variable {x m : Quad}

theorem degree9 (h : ContactData 9 4100 x m) :
    False := by
  have ha1 : m.a ≤ 1 → 865736 ≤ x.a :=
    h.ca.lower (M:=1) 291 39 134262 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have ha2 : m.a ≤ 2 → 754662 ≤ x.a :=
    h.ca.lower (M:=2) 253 62 245336 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hb1 : m.b ≤ 1 → 875445 ≤ x.b :=
    h.cb.lower (M:=1) 402 50 124553 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hb2 : m.b ≤ 2 → 764444 ≤ x.b :=
    h.cb.lower (M:=2) 497 117 235554 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc1 : m.c ≤ 1 → 879484 ≤ x.c :=
    h.cc.lower (M:=1) 681 82 120514 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc2 : m.c ≤ 2 → 768374 ≤ x.c :=
    h.cc.lower (M:=2) 622 144 231624 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc3 : m.c ≤ 3 → 657253 ≤ x.c :=
    h.cc.lower (M:=3) 645 221 342745 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hd1 : m.d ≤ 1 → 872593 ≤ x.d :=
    h.cd.lower (M:=1) 393 50 127405 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hd2 : m.d ≤ 2 → 761474 ≤ x.d :=
    h.cd.lower (M:=2) 386 92 238524 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have la : 2 ≤ m.a := by
    by_contra! hm
    have hx : x.a ≤ 800899 := h.hx.1
    have hl := ha1 (by omega)
    omega
  have lb : 2 ≤ m.b := by
    by_contra! hm
    have hx : x.b ≤ 820199 := h.hx.2.1
    have hl := hb1 (by omega)
    omega
  have lc : 2 ≤ m.c := by
    by_contra! hm
    have hx : x.c ≤ 833899 := h.hx.2.2.1
    have hl := hc1 (by omega)
    omega
  have ld : 2 ≤ m.d := by
    by_contra! hm
    have hx : x.d ≤ 844599 := h.hx.2.2.2
    have hl := hd1 (by omega)
    omega
  have e0 : 2 < m.b ∨ 3 < m.c := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 669 ⟨0,764444,657253,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb2 hq,hc3 hr,Nat.zero_le _⟩
  have e1 : 3 < m.c ∨ 2 < m.d := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 48 ⟨0,0,657253,761474⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc3 hq,hd2 hr⟩
  have e2 : 2 < m.a ∨ 2 < m.c := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 2 ⟨754662,0,768374,0⟩ (by decide +kernel)
      ⟨ha2 hq,Nat.zero_le _,hc2 hr,Nat.zero_le _⟩
  have h₁ := h.cut₁
  have h₂ := h.cut₂
  clear * - h₁ h₂ la lb lc ld e0 e1 e2
  omega

theorem degree10 (h : ContactData 10 4100 x m) :
    False := by
  have ha1 : m.a ≤ 1 → 876431 ≤ x.a :=
    h.ca.lower (M:=1) 300 37 123567 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have ha2 : m.a ≤ 2 → 776431 ≤ x.a :=
    h.ca.lower (M:=2) 300 67 223567 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have ha3 : m.a ≤ 3 → 676431 ≤ x.a :=
    h.ca.lower (M:=3) 300 97 323567 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hb1 : m.b ≤ 1 → 886401 ≤ x.b :=
    h.cb.lower (M:=1) 520 59 113597 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hb2 : m.b ≤ 2 → 786401 ≤ x.b :=
    h.cb.lower (M:=2) 520 111 213597 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hb3 : m.b ≤ 3 → 686401 ≤ x.b :=
    h.cb.lower (M:=3) 520 163 313597 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc1 : m.c ≤ 1 → 890389 ≤ x.c :=
    h.cc.lower (M:=1) 767 84 109609 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc2 : m.c ≤ 2 → 790378 ≤ x.c :=
    h.cc.lower (M:=2) 735 154 209620 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc3 : m.c ≤ 3 → 690381 ≤ x.c :=
    h.cc.lower (M:=3) 756 234 309617 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hd1 : m.d ≤ 1 → 883323 ≤ x.d :=
    h.cd.lower (M:=1) 412 48 116675 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hd2 : m.d ≤ 2 → 783323 ≤ x.d :=
    h.cd.lower (M:=2) 448 97 216675 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hd3 : m.d ≤ 3 → 683323 ≤ x.d :=
    h.cd.lower (M:=3) 436 138 316675 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have la : 2 ≤ m.a := by
    by_contra! hm
    have hx : x.a ≤ 800899 := h.hx.1
    have hl := ha1 (by omega)
    omega
  have lb : 2 ≤ m.b := by
    by_contra! hm
    have hx : x.b ≤ 820199 := h.hx.2.1
    have hl := hb1 (by omega)
    omega
  have lc : 2 ≤ m.c := by
    by_contra! hm
    have hx : x.c ≤ 833899 := h.hx.2.2.1
    have hl := hc1 (by omega)
    omega
  have ld : 2 ≤ m.d := by
    by_contra! hm
    have hx : x.d ≤ 844599 := h.hx.2.2.2
    have hl := hd1 (by omega)
    omega
  have e0 : 3 < m.b ∨ 2 < m.c := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 47 ⟨0,686401,790378,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb3 hq,hc2 hr,Nat.zero_le _⟩
  have e1 : 3 < m.c ∨ 2 < m.d := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 48 ⟨0,0,690381,783323⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc3 hq,hd2 hr⟩
  have e2 : 3 < m.a ∨ 2 < m.b := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 57 ⟨676431,786401,0,0⟩ (by decide +kernel)
      ⟨ha3 hq,hb2 hr,Nat.zero_le _,Nat.zero_le _⟩
  have e3 : 2 < m.a ∨ 3 < m.d := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 58 ⟨776431,0,0,683323⟩ (by decide +kernel)
      ⟨ha2 hq,Nat.zero_le _,Nat.zero_le _,hd3 hr⟩
  have e4 : 2 < m.b ∨ 3 < m.c := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 41 ⟨0,786401,690381,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb2 hq,hc3 hr,Nat.zero_le _⟩
  have h₁ := h.cut₁
  have h₂ := h.cut₂
  clear * - h₁ h₂ la lb lc ld e0 e1 e2 e3 e4
  omega

theorem degree11 (h : ContactData 11 4100 x m) :
    m = ⟨3,4,2,4⟩ := by
  have ha1 : m.a ≤ 1 → 885086 ≤ x.a :=
    h.ca.lower (M:=1) 340 39 114912 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have ha2 : m.a ≤ 2 → 794172 ≤ x.a :=
    h.ca.lower (M:=2) 321 66 205826 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have ha3 : m.a ≤ 3 → 703282 ≤ x.a :=
    h.ca.lower (M:=3) 344 102 296716 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hb1 : m.b ≤ 1 → 895246 ≤ x.b :=
    h.cb.lower (M:=1) 583 61 104752 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hb2 : m.b ≤ 2 → 804337 ≤ x.b :=
    h.cb.lower (M:=2) 583 114 195661 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hb3 : m.b ≤ 3 → 713438 ≤ x.b :=
    h.cb.lower (M:=3) 590 169 286560 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc1 : m.c ≤ 1 → 899315 ≤ x.c :=
    h.cc.lower (M:=1) 835 84 100683 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc2 : m.c ≤ 2 → 808398 ≤ x.c :=
    h.cc.lower (M:=2) 825 158 191600 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc3 : m.c ≤ 3 → 717488 ≤ x.c :=
    h.cc.lower (M:=3) 825 233 282510 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc4 : m.c ≤ 4 → 626579 ≤ x.c :=
    h.cc.lower (M:=4) 825 308 373419 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hd1 : m.d ≤ 1 → 892132 ≤ x.d :=
    h.cd.lower (M:=1) 492 53 107866 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hd2 : m.d ≤ 2 → 801181 ≤ x.d :=
    h.cd.lower (M:=2) 448 89 198817 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hd3 : m.d ≤ 3 → 710326 ≤ x.d :=
    h.cd.lower (M:=3) 487 141 289672 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have la : 2 ≤ m.a := by
    by_contra! hm
    have hx : x.a ≤ 800899 := h.hx.1
    have hl := ha1 (by omega)
    omega
  have lb : 2 ≤ m.b := by
    by_contra! hm
    have hx : x.b ≤ 820199 := h.hx.2.1
    have hl := hb1 (by omega)
    omega
  have lc : 2 ≤ m.c := by
    by_contra! hm
    have hx : x.c ≤ 833899 := h.hx.2.2.1
    have hl := hc1 (by omega)
    omega
  have ld : 2 ≤ m.d := by
    by_contra! hm
    have hx : x.d ≤ 844599 := h.hx.2.2.2
    have hl := hd1 (by omega)
    omega
  have e0 : 3 < m.b ∨ 3 < m.c := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 55 ⟨0,713438,717488,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb3 hq,hc3 hr,Nat.zero_le _⟩
  have e1 : 4 < m.c ∨ 2 < m.d := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 48 ⟨0,0,626579,801181⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc4 hq,hd2 hr⟩
  have e2 : 3 < m.a ∨ 3 < m.b := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 57 ⟨703282,713438,0,0⟩ (by decide +kernel)
      ⟨ha3 hq,hb3 hr,Nat.zero_le _,Nat.zero_le _⟩
  have e3 : 2 < m.c ∨ 3 < m.d := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 27 ⟨0,0,808398,710326⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc2 hq,hd3 hr⟩
  have e4 : 2 < m.a ∨ 3 < m.c := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 13 ⟨794172,0,717488,0⟩ (by decide +kernel)
      ⟨ha2 hq,Nat.zero_le _,hc3 hr,Nat.zero_le _⟩
  have e5 : 2 < m.b ∨ 4 < m.c := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 30 ⟨0,804337,626579,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb2 hq,hc4 hr,Nat.zero_le _⟩
  have h₁ := h.cut₁
  have h₂ := h.cut₂
  clear * - h₁ h₂ la lb lc ld e0 e1 e2 e3 e4 e5
  cases m
  simp only [Quad.mk.injEq] at *
  omega

theorem degree12 (h : ContactData 12 4100 x m) :
    m = ⟨3,4,3,4⟩ ∨ m = ⟨4,3,4,3⟩ := by
  have ha2 : m.a ≤ 2 → 808980 ≤ x.a :=
    h.ca.lower (M:=2) 393 75 191018 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have ha3 : m.a ≤ 3 → 725663 ≤ x.a :=
    h.ca.lower (M:=3) 383 105 274335 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hb1 : m.b ≤ 1 → 902627 ≤ x.b :=
    h.cb.lower (M:=1) 658 64 97371 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hb2 : m.b ≤ 2 → 819296 ≤ x.b :=
    h.cb.lower (M:=2) 670 121 180702 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hb3 : m.b ≤ 3 → 735940 ≤ x.b :=
    h.cb.lower (M:=3) 663 175 264058 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hb4 : m.b ≤ 4 → 652618 ≤ x.b :=
    h.cb.lower (M:=4) 622 216 347380 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc1 : m.c ≤ 1 → 906747 ≤ x.c :=
    h.cc.lower (M:=1) 923 86 93251 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc2 : m.c ≤ 2 → 823395 ≤ x.c :=
    h.cc.lower (M:=2) 980 173 176603 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc3 : m.c ≤ 3 → 740076 ≤ x.c :=
    h.cc.lower (M:=3) 889 231 259922 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc4 : m.c ≤ 4 → 656736 ≤ x.c :=
    h.cc.lower (M:=4) 880 302 343262 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc5 : m.c ≤ 5 → 573401 ≤ x.c :=
    h.cc.lower (M:=5) 905 386 426597 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hd1 : m.d ≤ 1 → 899476 ≤ x.d :=
    h.cd.lower (M:=1) 518 52 100522 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hd2 : m.d ≤ 2 → 816110 ≤ x.d :=
    h.cd.lower (M:=2) 517 95 183888 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hd3 : m.d ≤ 3 → 732805 ≤ x.d :=
    h.cd.lower (M:=3) 513 137 267193 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hd4 : m.d ≤ 4 → 649466 ≤ x.d :=
    h.cd.lower (M:=4) 508 178 350532 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have la : 3 ≤ m.a := by
    by_contra! hm
    have hx : x.a ≤ 800899 := h.hx.1
    have hl := ha2 (by omega)
    omega
  have lb : 2 ≤ m.b := by
    by_contra! hm
    have hx : x.b ≤ 820199 := h.hx.2.1
    have hl := hb1 (by omega)
    omega
  have lc : 2 ≤ m.c := by
    by_contra! hm
    have hx : x.c ≤ 833899 := h.hx.2.2.1
    have hl := hc1 (by omega)
    omega
  have ld : 2 ≤ m.d := by
    by_contra! hm
    have hx : x.d ≤ 844599 := h.hx.2.2.2
    have hl := hd1 (by omega)
    omega
  have e0 : 3 < m.b ∨ 3 < m.c := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 41 ⟨0,735940,740076,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb3 hq,hc3 hr,Nat.zero_le _⟩
  have e1 : 4 < m.c ∨ 2 < m.d := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 48 ⟨0,0,656736,816110⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc4 hq,hd2 hr⟩
  have e2 : 2 < m.c ∨ 4 < m.d := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 22 ⟨0,0,823395,649466⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc2 hq,hd4 hr⟩
  have e3 : 2 < m.b ∨ 5 < m.c := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 45 ⟨0,819296,573401,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb2 hq,hc5 hr,Nat.zero_le _⟩
  have e4 : 3 < m.a ∨ 3 < m.d := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 58 ⟨725663,0,0,732805⟩ (by decide +kernel)
      ⟨ha3 hq,Nat.zero_le _,Nat.zero_le _,hd3 hr⟩
  have e5 : 3 < m.c ∨ 3 < m.d := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 130 ⟨0,0,740076,732805⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc3 hq,hd3 hr⟩
  have e6 : 4 < m.b ∨ 2 < m.c := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 42 ⟨0,652618,823395,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb4 hq,hc2 hr,Nat.zero_le _⟩
  have h₁ := h.cut₁
  have h₂ := h.cut₂
  clear * - h₁ h₂ la lb lc ld e0 e1 e2 e3 e4 e5 e6
  cases m
  simp only [Quad.mk.injEq] at *
  omega

theorem degree13 (h : ContactData 13 4100 x m) :
    False := by
  have ha2 : m.a ≤ 2 → 821516 ≤ x.a :=
    h.ca.lower (M:=2) 415 74 178482 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have ha4 : m.a ≤ 4 → 667406 ≤ x.a :=
    h.ca.lower (M:=4) 355 118 332592 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hb2 : m.b ≤ 2 → 831927 ≤ x.b :=
    h.cb.lower (M:=2) 762 128 168071 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hb3 : m.b ≤ 3 → 755032 ≤ x.b :=
    h.cb.lower (M:=3) 731 179 244966 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hb4 : m.b ≤ 4 → 678107 ≤ x.b :=
    h.cb.lower (M:=4) 693 223 321891 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc2 : m.c ≤ 2 → 836108 ≤ x.c :=
    h.cc.lower (M:=2) 995 163 163890 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc3 : m.c ≤ 3 → 759189 ≤ x.c :=
    h.cc.lower (M:=3) 1026 247 240809 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc4 : m.c ≤ 4 → 682255 ≤ x.c :=
    h.cc.lower (M:=4) 979 311 317743 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc5 : m.c ≤ 5 → 605346 ≤ x.c :=
    h.cc.lower (M:=5) 1034 408 394652 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hd1 : m.d ≤ 1 → 905667 ≤ x.d :=
    h.cd.lower (M:=1) 605 57 94331 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hd2 : m.d ≤ 2 → 828750 ≤ x.d :=
    h.cd.lower (M:=2) 561 96 171248 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hd3 : m.d ≤ 3 → 751746 ≤ x.d :=
    h.cd.lower (M:=3) 532 132 248252 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have la : 3 ≤ m.a := by
    by_contra! hm
    have hx : x.a ≤ 800899 := h.hx.1
    have hl := ha2 (by omega)
    omega
  have lb : 3 ≤ m.b := by
    by_contra! hm
    have hx : x.b ≤ 820199 := h.hx.2.1
    have hl := hb2 (by omega)
    omega
  have lc : 3 ≤ m.c := by
    by_contra! hm
    have hx : x.c ≤ 833899 := h.hx.2.2.1
    have hl := hc2 (by omega)
    omega
  have ld : 2 ≤ m.d := by
    by_contra! hm
    have hx : x.d ≤ 844599 := h.hx.2.2.2
    have hl := hd1 (by omega)
    omega
  have e0 : 4 < m.c ∨ 3 < m.d := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 48 ⟨0,0,682255,751746⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc4 hq,hd3 hr⟩
  have e1 : 4 < m.b ∨ 3 < m.c := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 60 ⟨0,678107,759189,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb4 hq,hc3 hr,Nat.zero_le _⟩
  have e2 : 4 < m.a ∨ 3 < m.b := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 78 ⟨667406,755032,0,0⟩ (by decide +kernel)
      ⟨ha4 hq,hb3 hr,Nat.zero_le _,Nat.zero_le _⟩
  have e3 : 5 < m.c ∨ 2 < m.d := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 54 ⟨0,0,605346,828750⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc5 hq,hd2 hr⟩
  have h₁ := h.cut₁
  have h₂ := h.cut₂
  clear * - h₁ h₂ la lb lc ld e0 e1 e2 e3
  omega

theorem degree14 (h : ContactData 14 4100 x m) :
    m = ⟨3,4,4,5⟩ ∨ m = ⟨4,4,4,4⟩ := by
  have ha2 : m.a ≤ 2 → 832179 ≤ x.a :=
    h.ca.lower (M:=2) 495 83 167819 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have ha3 : m.a ≤ 3 → 760809 ≤ x.a :=
    h.ca.lower (M:=3) 456 109 239189 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have ha4 : m.a ≤ 4 → 689421 ≤ x.a :=
    h.ca.lower (M:=4) 451 140 310577 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have ha5 : m.a ≤ 5 → 617945 ≤ x.a :=
    h.ca.lower (M:=5) 453 173 382053 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hb2 : m.b ≤ 2 → 842787 ≤ x.b :=
    h.cb.lower (M:=2) 821 129 157211 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hb3 : m.b ≤ 3 → 771374 ≤ x.b :=
    h.cb.lower (M:=3) 792 181 228624 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hb4 : m.b ≤ 4 → 699913 ≤ x.b :=
    h.cb.lower (M:=4) 830 249 300085 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc2 : m.c ≤ 2 → 847003 ≤ x.c :=
    h.cc.lower (M:=2) 1092 167 152995 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc3 : m.c ≤ 3 → 775574 ≤ x.c :=
    h.cc.lower (M:=3) 1092 245 224424 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc5 : m.c ≤ 5 → 632717 ≤ x.c :=
    h.cc.lower (M:=5) 1092 401 367281 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hd1 : m.d ≤ 1 → 910998 ≤ x.d :=
    h.cd.lower (M:=1) 630 56 89000 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hd2 : m.d ≤ 2 → 839569 ≤ x.d :=
    h.cd.lower (M:=2) 630 101 160429 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hd3 : m.d ≤ 3 → 768140 ≤ x.d :=
    h.cd.lower (M:=3) 630 146 231858 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hd4 : m.d ≤ 4 → 696712 ≤ x.d :=
    h.cd.lower (M:=4) 630 191 303286 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have la : 3 ≤ m.a := by
    by_contra! hm
    have hx : x.a ≤ 800899 := h.hx.1
    have hl := ha2 (by omega)
    omega
  have lb : 3 ≤ m.b := by
    by_contra! hm
    have hx : x.b ≤ 820199 := h.hx.2.1
    have hl := hb2 (by omega)
    omega
  have lc : 3 ≤ m.c := by
    by_contra! hm
    have hx : x.c ≤ 833899 := h.hx.2.2.1
    have hl := hc2 (by omega)
    omega
  have ld : 2 ≤ m.d := by
    by_contra! hm
    have hx : x.d ≤ 844599 := h.hx.2.2.2
    have hl := hd1 (by omega)
    omega
  have e0 : 5 < m.c ∨ 3 < m.d := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 48 ⟨0,0,632717,768140⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc5 hq,hd3 hr⟩
  have e1 : 3 < m.b ∨ 5 < m.c := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 669 ⟨0,771374,632717,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb3 hq,hc5 hr,Nat.zero_le _⟩
  have e2 : 4 < m.b ∨ 3 < m.c := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 60 ⟨0,699913,775574,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb4 hq,hc3 hr,Nat.zero_le _⟩
  have e3 : 3 < m.a ∨ 4 < m.d := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 16 ⟨760809,0,0,696712⟩ (by decide +kernel)
      ⟨ha3 hq,Nat.zero_le _,Nat.zero_le _,hd4 hr⟩
  have e4 : 3 < m.c ∨ 4 < m.d := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 27 ⟨0,0,775574,696712⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc3 hq,hd4 hr⟩
  have e5 : 4 < m.a ∨ 3 < m.b := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 57 ⟨689421,771374,0,0⟩ (by decide +kernel)
      ⟨ha4 hq,hb3 hr,Nat.zero_le _,Nat.zero_le _⟩
  have e6 : 3 < m.a ∨ 3 < m.c := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 2 ⟨760809,0,775574,0⟩ (by decide +kernel)
      ⟨ha3 hq,Nat.zero_le _,hc3 hr,Nat.zero_le _⟩
  have extra : 5 < m.a ∨ 3 < m.b ∨ 2 < m.d := by
    by_contra! hh
    obtain ⟨ha,hb,hd⟩ := hh
    exact h.exclude147 ((by decide : 611204 ≤ 617945) |>.trans (ha5 ha))
      ((by decide : 746800 ≤ 771374) |>.trans (hb3 hb))
      ((by decide : 838870 ≤ 839569) |>.trans (hd2 hd))
  have h₁ := h.cut₁
  have h₂ := h.cut₂
  clear * - h₁ h₂ la lb lc ld e0 e1 e2 e3 e4 e5 e6 extra
  cases m
  simp only [Quad.mk.injEq] at *
  omega

theorem degree15 (h : ContactData 15 4100 x m) :
    m = ⟨4,5,4,4⟩ ∨ m = ⟨5,3,6,3⟩ := by
  have ha2 : m.a ≤ 2 → 841561 ≤ x.a :=
    h.ca.lower (M:=2) 518 82 158437 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have ha3 : m.a ≤ 3 → 774905 ≤ x.a :=
    h.ca.lower (M:=3) 489 110 225093 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have ha4 : m.a ≤ 4 → 708273 ≤ x.a :=
    h.ca.lower (M:=4) 487 142 291725 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hb2 : m.b ≤ 2 → 852201 ≤ x.b :=
    h.cb.lower (M:=2) 853 126 147797 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hb3 : m.b ≤ 3 → 785542 ≤ x.b :=
    h.cb.lower (M:=3) 835 179 214456 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hb4 : m.b ≤ 4 → 718856 ≤ x.b :=
    h.cb.lower (M:=4) 797 224 281142 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hb5 : m.b ≤ 5 → 652192 ≤ x.b :=
    h.cb.lower (M:=5) 811 282 347806 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc2 : m.c ≤ 2 → 856413 ≤ x.c :=
    h.cc.lower (M:=2) 1275 183 143585 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc3 : m.c ≤ 3 → 789774 ≤ x.c :=
    h.cc.lower (M:=3) 1161 244 210224 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc4 : m.c ≤ 4 → 723107 ≤ x.c :=
    h.cc.lower (M:=4) 1174 325 276891 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc5 : m.c ≤ 5 → 656432 ≤ x.c :=
    h.cc.lower (M:=5) 1147 394 343566 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hd2 : m.d ≤ 2 → 848953 ≤ x.d :=
    h.cd.lower (M:=2) 689 104 151045 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hd3 : m.d ≤ 3 → 782259 ≤ x.d :=
    h.cd.lower (M:=3) 703 153 217739 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hd4 : m.d ≤ 4 → 715625 ≤ x.d :=
    h.cd.lower (M:=4) 693 197 284373 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have la : 3 ≤ m.a := by
    by_contra! hm
    have hx : x.a ≤ 800899 := h.hx.1
    have hl := ha2 (by omega)
    omega
  have lb : 3 ≤ m.b := by
    by_contra! hm
    have hx : x.b ≤ 820199 := h.hx.2.1
    have hl := hb2 (by omega)
    omega
  have lc : 3 ≤ m.c := by
    by_contra! hm
    have hx : x.c ≤ 833899 := h.hx.2.2.1
    have hl := hc2 (by omega)
    omega
  have ld : 3 ≤ m.d := by
    by_contra! hm
    have hx : x.d ≤ 844599 := h.hx.2.2.2
    have hl := hd2 (by omega)
    omega
  have e0 : 4 < m.b ∨ 4 < m.c := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 55 ⟨0,718856,723107,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb4 hq,hc4 hr,Nat.zero_le _⟩
  have e1 : 5 < m.c ∨ 3 < m.d := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 48 ⟨0,0,656432,782259⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc5 hq,hd3 hr⟩
  have e2 : 4 < m.a ∨ 4 < m.b := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 57 ⟨708273,718856,0,0⟩ (by decide +kernel)
      ⟨ha4 hq,hb4 hr,Nat.zero_le _,Nat.zero_le _⟩
  have e3 : 5 < m.b ∨ 3 < m.c := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 47 ⟨0,652192,789774,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb5 hq,hc3 hr,Nat.zero_le _⟩
  have e4 : 3 < m.a ∨ 4 < m.c := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 650 ⟨774905,0,723107,0⟩ (by decide +kernel)
      ⟨ha3 hq,Nat.zero_le _,hc4 hr,Nat.zero_le _⟩
  have e5 : 3 < m.b ∨ 5 < m.c := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 669 ⟨0,785542,656432,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb3 hq,hc5 hr,Nat.zero_le _⟩
  have e6 : 3 < m.c ∨ 4 < m.d := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 27 ⟨0,0,789774,715625⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc3 hq,hd4 hr⟩
  have h₁ := h.cut₁
  have h₂ := h.cut₂
  clear * - h₁ h₂ la lb lc ld e0 e1 e2 e3 e4 e5 e6
  cases m
  simp only [Quad.mk.injEq] at *
  omega

theorem degree11Strong (h : ContactData 11 3000 x m) :
    False := by
  have ha3 : m.a ≤ 3 → 706722 ≤ x.a :=
    h.ca.lower (M:=3) 406 119 293276 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hc2 : m.c ≤ 2 → 809798 ≤ x.c :=
    h.cc.lower (M:=2) 952 181 190200 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have e0 : 3 < m.a ∨ 2 < m.c := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 37 ⟨706722,0,809798,0⟩ (by decide +kernel)
      ⟨ha3 hq,Nat.zero_le _,hc2 hr,Nat.zero_le _⟩
  have hprev := h.weaken.degree11
  clear * - hprev e0
  rw [hprev] at e0
  exact absurd e0 (by decide)

theorem degree12Strong (h : ContactData 12 3000 x m) :
    m = ⟨3,4,3,4⟩ := by
  have hc4 : m.c ≤ 4 → 658172 ≤ x.c :=
    h.cc.lower (M:=4) 1068 365 341826 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hd3 : m.d ≤ 3 → 735273 ≤ x.d :=
    h.cd.lower (M:=3) 616 163 264725 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have e0 : 4 < m.c ∨ 3 < m.d := by
    by_contra! hh
    obtain ⟨hq,hr⟩ := hh
    exact h.exclude 48 ⟨0,0,658172,735273⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc4 hq,hd3 hr⟩
  have hprev := h.weaken.degree12
  clear * - hprev e0
  rcases hprev with he|he
  · exact he
  · rw [he] at e0
    exact absurd e0 (by decide)


end Erdos699.Peaks.Eight.Quint.Geo.ContactData
