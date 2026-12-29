module

public import Erdos699.EightExtendedData
public import Erdos699.EightExtendedOrders
import Mathlib.Tactic.ClearExcept

/-! # Occupied section orders in degree 21 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Extended
open Nine
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000

theorem Data.degree21 {x m : Quad} (h : Data 21 x m)
    (h₁ : 33*m.a + 77*m.b + 91*m.c + 58*m.d ≤ 76*21)
    (_h₂ : 55*m.a + 116*m.b + 110*m.c + 101*m.d ≤ 116*21) : Orders 21 m := by
  have ha3 : m.a ≤ 3 → 833926 ≤ x.a :=
    h.ca.lower 3 833926 [(1944,296,152300),(1287,201,156232),(1087,173,159219),(971,157,161762),(842,138,163979),(723,120,166072)] (by decide +kernel)
  have ha4 : m.a ≤ 4 → 786365 ≤ x.a :=
    h.ca.lower 4 786365 [(1831,366,199930),(1374,280,203836),(1093,226,206835),(989,207,209374),(851,180,211599),(768,164,213633)] (by decide +kernel)
  have ha5 : m.a ≤ 5 → 738746 ≤ x.a :=
    h.ca.lower 5 738746 [(1903,471,247541),(1416,356,251462),(1081,275,254459),(938,241,257005),(818,212,259255),(785,205,261236)] (by decide +kernel)
  have ha6 : m.a ≤ 6 → 691141 ≤ x.a :=
    h.ca.lower 6 691141 [(1928,569,295161),(1331,398,299076),(1096,331,302072),(949,289,304605),(828,254,306848),(787,243,308857)] (by decide +kernel)
  have ha7 : m.a ≤ 7 → 643509 ≤ x.a :=
    h.ca.lower 7 643509 [(1914,656,342775),(1353,469,346689),(1084,379,349696),(974,343,352228),(855,303,354468),(766,273,356489)] (by decide +kernel)
  have hb3 : m.b ≤ 3 → 843766 ≤ x.b :=
    h.cb.lower 3 843766 [(1944,296,152300),(1287,201,156232)] (by decide +kernel)
  have hb4 : m.b ≤ 4 → 796162 ≤ x.b :=
    h.cb.lower 4 796162 [(1831,366,199930),(1374,280,203836)] (by decide +kernel)
  have hb5 : m.b ≤ 5 → 748536 ≤ x.b :=
    h.cb.lower 5 748536 [(1903,471,247541),(1416,356,251462)] (by decide +kernel)
  have hb6 : m.b ≤ 6 → 700922 ≤ x.b :=
    h.cb.lower 6 700922 [(1928,569,295161),(1331,398,299076)] (by decide +kernel)
  have hb7 : m.b ≤ 7 → 653309 ≤ x.b :=
    h.cb.lower 7 653309 [(1914,656,342775),(1353,469,346689)] (by decide +kernel)
  have hc3 : m.c ≤ 3 → 847698 ≤ x.c :=
    h.cc.lower 3 847698 [(1944,296,152300)] (by decide +kernel)
  have hc4 : m.c ≤ 4 → 800068 ≤ x.c :=
    h.cc.lower 4 800068 [(1831,366,199930)] (by decide +kernel)
  have hc5 : m.c ≤ 5 → 752457 ≤ x.c :=
    h.cc.lower 5 752457 [(1903,471,247541)] (by decide +kernel)
  have hc7 : m.c ≤ 7 → 657223 ≤ x.c :=
    h.cc.lower 7 657223 [(1914,656,342775)] (by decide +kernel)
  have hc8 : m.c ≤ 8 → 609604 ≤ x.c :=
    h.cc.lower 8 609604 [(1929,753,390394)] (by decide +kernel)
  have hd2 : m.d ≤ 2 → 888362 ≤ x.d :=
    h.cd.lower 2 888362 [(1959,205,104681),(1345,146,108603),(1192,133,111636)] (by decide +kernel)
  have hd3 : m.d ≤ 3 → 840779 ≤ x.d :=
    h.cd.lower 3 840779 [(1944,296,152300),(1287,201,156232),(1087,173,159219)] (by decide +kernel)
  have hd5 : m.d ≤ 5 → 745539 ≤ x.d :=
    h.cd.lower 5 745539 [(1903,471,247541),(1416,356,251462),(1081,275,254459)] (by decide +kernel)
  have hd6 : m.d ≤ 6 → 697926 ≤ x.d :=
    h.cd.lower 6 697926 [(1928,569,295161),(1331,398,299076),(1096,331,302072)] (by decide +kernel)
  have la : 4 ≤ m.a := by
    by_contra! hm
    exact (show 800899 < 833926 by decide).not_ge
      ((ha3 (by omega)).trans h.hx.1)
  have lb : 4 ≤ m.b := by
    by_contra! hm
    exact (show 820199 < 843766 by decide).not_ge
      ((hb3 (by omega)).trans h.hx.2.1)
  have lc : 4 ≤ m.c := by
    by_contra! hm
    exact (show 833899 < 847698 by decide).not_ge
      ((hc3 (by omega)).trans h.hx.2.2.1)
  have ld : 3 ≤ m.d := by
    by_contra! hm
    exact (show 844599 < 888362 by decide).not_ge
      ((hd2 (by omega)).trans h.hx.2.2.2)
  have e0 : 5 ≤ m.c ∨ 7 ≤ m.d := by
    by_contra! hh
    obtain ⟨u2,u3⟩ := hh
    exact h.exclude 27 ⟨0,0,800068,697926⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc4 (Nat.le_of_lt_succ u2),hd6 (Nat.le_of_lt_succ u3)⟩
  have e1 : 5 ≤ m.a ∨ 6 ≤ m.c := by
    by_contra! hh
    obtain ⟨u0,u2⟩ := hh
    exact h.exclude 2 ⟨786365,0,752457,0⟩ (by decide +kernel)
      ⟨ha4 (Nat.le_of_lt_succ u0),Nat.zero_le _,hc5 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e2 : 9 ≤ m.c ∨ 6 ≤ m.d := by
    by_contra! hh
    obtain ⟨u2,u3⟩ := hh
    exact h.exclude 48 ⟨0,0,609604,745539⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc8 (Nat.le_of_lt_succ u2),hd5 (Nat.le_of_lt_succ u3)⟩
  have e3 : 6 ≤ m.b ∨ 8 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 669 ⟨0,748536,657223,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb5 (Nat.le_of_lt_succ u1),hc7 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e4 : 5 ≤ m.a ∨ 7 ≤ m.b := by
    by_contra! hh
    obtain ⟨u0,u1⟩ := hh
    exact h.exclude 271 ⟨786365,700922,0,0⟩ (by decide +kernel)
      ⟨ha4 (Nat.le_of_lt_succ u0),hb6 (Nat.le_of_lt_succ u1),Nat.zero_le _,Nat.zero_le _⟩
  have e5 : 7 ≤ m.b ∨ 6 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 691 ⟨0,700922,752457,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb6 (Nat.le_of_lt_succ u1),hc5 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e6 : 8 ≤ m.b ∨ 5 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 43 ⟨0,653309,800068,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb7 (Nat.le_of_lt_succ u1),hc4 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e7 : 6 ≤ m.a ∨ 5 ≤ m.c := by
    by_contra! hh
    obtain ⟨u0,u2⟩ := hh
    exact h.exclude 11 ⟨738746,0,800068,0⟩ (by decide +kernel)
      ⟨ha5 (Nat.le_of_lt_succ u0),Nat.zero_le _,hc4 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e8 : 6 ≤ m.a ∨ 7 ≤ m.d := by
    by_contra! hh
    obtain ⟨u0,u3⟩ := hh
    exact h.exclude 16 ⟨738746,0,0,697926⟩ (by decide +kernel)
      ⟨ha5 (Nat.le_of_lt_succ u0),Nat.zero_le _,Nat.zero_le _,hd6 (Nat.le_of_lt_succ u3)⟩
  have e9 : 7 ≤ m.a ∨ 6 ≤ m.b := by
    by_contra! hh
    obtain ⟨u0,u1⟩ := hh
    exact h.exclude 57 ⟨691141,748536,0,0⟩ (by decide +kernel)
      ⟨ha6 (Nat.le_of_lt_succ u0),hb5 (Nat.le_of_lt_succ u1),Nat.zero_le _,Nat.zero_le _⟩
  have e10 : 8 ≤ m.a ∨ 5 ≤ m.b ∨ 4 ≤ m.d := by
    by_contra! hh
    obtain ⟨u0,u1,u3⟩ := hh
    exact h.exclude 91 ⟨643509,796162,0,840779⟩ (by decide +kernel)
      ⟨ha7 (Nat.le_of_lt_succ u0),hb4 (Nat.le_of_lt_succ u1),Nat.zero_le _,hd3 (Nat.le_of_lt_succ u3)⟩
  clear * - h₁ _h₂ la lb lc ld e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  simp only [Orders,Quad.LE]
  rcases e2 with v0|v0
  · rcases e4 with v1|v1
    · rcases e9 with v2|v2
      · rcases e10 with v3|v3|v3
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨v3,lb,v0,ld⟩))))))
        · exfalso
          clear * - h₁ v2 v3 v0 ld
          omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v2,lb,v0,v3⟩)))))
      · exfalso
        clear * - h₁ v1 v2 v0 ld
        omega
    · exfalso
      clear * - h₁ la v1 v0 ld
      omega
  · rcases e3 with v1|v1
    · rcases e5 with v2|v2
      · rcases e7 with v3|v3
        · rcases e0 with v4|v4
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v3,v2,v4,v0⟩)))
          · rcases e6 with v5|v5
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v3,v5,lc,v4⟩))))
            · exact Or.inr (Or.inl ⟨le_trans (by decide : 5 ≤ 6) v3,v2,v5,v4⟩)
        · rcases e8 with v4|v4
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v4,v2,v3,v0⟩)))
          · rcases e1 with v5|v5
            · exact Or.inr (Or.inl ⟨v5,v2,v3,v4⟩)
            · exfalso
              clear * - h₁ la v2 v5 v4
              omega
      · rcases e8 with v3|v3
        · exact Or.inr (Or.inr (Or.inl ⟨v3,v1,v2,v0⟩))
        · rcases e4 with v4|v4
          · exact Or.inl ⟨v4,v1,v2,v3⟩
          · exfalso
            clear * - h₁ la v4 v2 v3
            omega
    · rcases e9 with v2|v2
      · exfalso
        clear * - h₁ v2 lb v1 v0
        omega
      · exfalso
        clear * - h₁ la v2 v1 v0
        omega

end Erdos699.Peaks.Eight.Quint.Geo.High.Extended
