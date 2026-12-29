module

public import Erdos699.EightExtendedData
public import Erdos699.EightExtendedOrders
import Mathlib.Tactic.ClearExcept

/-! # Occupied section orders in degree 27 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Extended
open Nine
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000

theorem Data.degree27 {x m : Quad} (h : Data 27 x m)
    (h₁ : 33*m.a + 77*m.b + 91*m.c + 58*m.d ≤ 76*27)
    (_h₂ : 55*m.a + 116*m.b + 110*m.c + 101*m.d ≤ 116*27) : Orders 27 m := by
  have ha4 : m.a ≤ 4 → 828310 ≤ x.a :=
    h.ca.lower 4 828310 [(2000,316,158035),(1744,282,161738),(1475,243,164794),(1285,215,167370),(1144,194,169642),(1043,179,171688)] (by decide +kernel)
  have ha5 : m.a ≤ 5 → 791276 ≤ x.a :=
    h.ca.lower 5 791276 [(1979,386,195084),(1736,345,198774),(1462,295,201827),(1243,254,204401),(1118,231,206682),(1040,217,208722)] (by decide +kernel)
  have ha6 : m.a ≤ 6 → 754233 ≤ x.a :=
    h.ca.lower 6 754233 [(1995,463,232116),(1722,406,235814),(1453,347,238865),(1247,301,241436),(1141,278,243708),(1046,257,245765)] (by decide +kernel)
  have ha7 : m.a ≤ 7 → 717190 ≤ x.a :=
    h.ca.lower 7 717190 [(1988,535,269150),(1873,511,272862),(1479,408,275910),(1275,355,278487),(1108,311,280750),(1008,285,282808)] (by decide +kernel)
  have ha8 : m.a ≤ 8 → 680162 ≤ x.a :=
    h.ca.lower 8 680162 [(1986,608,306179),(1788,554,309883),(1451,454,312936),(1268,400,315513),(1111,353,317795),(1032,330,319836)] (by decide +kernel)
  have ha9 : m.a ≤ 9 → 643078 ≤ x.a :=
    h.ca.lower 9 643078 [(1999,686,343207),(1747,606,346921),(1426,499,349979),(1217,429,352564),(1136,403,354816),(964,344,356920)] (by decide +kernel)
  have hb4 : m.b ≤ 4 → 838260 ≤ x.b :=
    h.cb.lower 4 838260 [(2000,316,158035),(1744,282,161738)] (by decide +kernel)
  have hb5 : m.b ≤ 5 → 801224 ≤ x.b :=
    h.cb.lower 5 801224 [(1979,386,195084),(1736,345,198774)] (by decide +kernel)
  have hb6 : m.b ≤ 6 → 764184 ≤ x.b :=
    h.cb.lower 6 764184 [(1995,463,232116),(1722,406,235814)] (by decide +kernel)
  have hb7 : m.b ≤ 7 → 727136 ≤ x.b :=
    h.cb.lower 7 727136 [(1988,535,269150),(1873,511,272862)] (by decide +kernel)
  have hb8 : m.b ≤ 8 → 690115 ≤ x.b :=
    h.cb.lower 8 690115 [(1986,608,306179),(1788,554,309883)] (by decide +kernel)
  have hb9 : m.b ≤ 9 → 653077 ≤ x.b :=
    h.cb.lower 9 653077 [(1999,686,343207),(1747,606,346921)] (by decide +kernel)
  have hc4 : m.c ≤ 4 → 841963 ≤ x.c :=
    h.cc.lower 4 841963 [(2000,316,158035)] (by decide +kernel)
  have hc5 : m.c ≤ 5 → 804914 ≤ x.c :=
    h.cc.lower 5 804914 [(1979,386,195084)] (by decide +kernel)
  have hc6 : m.c ≤ 6 → 767882 ≤ x.c :=
    h.cc.lower 6 767882 [(1995,463,232116)] (by decide +kernel)
  have hc7 : m.c ≤ 7 → 730848 ≤ x.c :=
    h.cc.lower 7 730848 [(1988,535,269150)] (by decide +kernel)
  have hc9 : m.c ≤ 9 → 656791 ≤ x.c :=
    h.cc.lower 9 656791 [(1999,686,343207)] (by decide +kernel)
  have hc10 : m.c ≤ 10 → 619751 ≤ x.c :=
    h.cc.lower 10 619751 [(1991,757,380247)] (by decide +kernel)
  have hc11 : m.c ≤ 11 → 582711 ≤ x.c :=
    h.cc.lower 11 582711 [(1994,832,417287)] (by decide +kernel)
  have hd3 : m.d ≤ 3 → 872245 ≤ x.d :=
    h.cd.lower 3 872245 [(1984,240,121004),(1644,205,124739),(1433,183,127753)] (by decide +kernel)
  have hd4 : m.d ≤ 4 → 835204 ≤ x.d :=
    h.cd.lower 4 835204 [(2000,316,158035),(1744,282,161738),(1475,243,164794)] (by decide +kernel)
  have hd6 : m.d ≤ 6 → 761133 ≤ x.d :=
    h.cd.lower 6 761133 [(1995,463,232116),(1722,406,235814),(1453,347,238865)] (by decide +kernel)
  have hd7 : m.d ≤ 7 → 724088 ≤ x.d :=
    h.cd.lower 7 724088 [(1988,535,269150),(1873,511,272862),(1479,408,275910)] (by decide +kernel)
  have hd8 : m.d ≤ 8 → 687062 ≤ x.d :=
    h.cd.lower 8 687062 [(1986,608,306179),(1788,554,309883),(1451,454,312936)] (by decide +kernel)
  have la : 5 ≤ m.a := by
    by_contra! hm
    exact (show 800899 < 828310 by decide).not_ge
      ((ha4 (by omega)).trans h.hx.1)
  have lb : 5 ≤ m.b := by
    by_contra! hm
    exact (show 820199 < 838260 by decide).not_ge
      ((hb4 (by omega)).trans h.hx.2.1)
  have lc : 5 ≤ m.c := by
    by_contra! hm
    exact (show 833899 < 841963 by decide).not_ge
      ((hc4 (by omega)).trans h.hx.2.2.1)
  have ld : 4 ≤ m.d := by
    by_contra! hm
    exact (show 844599 < 872245 by decide).not_ge
      ((hd3 (by omega)).trans h.hx.2.2.2)
  have e0 : 6 ≤ m.c ∨ 9 ≤ m.d := by
    by_contra! hh
    obtain ⟨u2,u3⟩ := hh
    exact h.exclude 27 ⟨0,0,804914,687062⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc5 (Nat.le_of_lt_succ u2),hd8 (Nat.le_of_lt_succ u3)⟩
  have e1 : 6 ≤ m.a ∨ 8 ≤ m.c := by
    by_contra! hh
    obtain ⟨u0,u2⟩ := hh
    exact h.exclude 13 ⟨791276,0,730848,0⟩ (by decide +kernel)
      ⟨ha5 (Nat.le_of_lt_succ u0),Nat.zero_le _,hc7 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e2 : 8 ≤ m.c ∨ 8 ≤ m.d := by
    by_contra! hh
    obtain ⟨u2,u3⟩ := hh
    exact h.exclude 130 ⟨0,0,730848,724088⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc7 (Nat.le_of_lt_succ u2),hd7 (Nat.le_of_lt_succ u3)⟩
  have e3 : 6 ≤ m.b ∨ 11 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 30 ⟨0,801224,619751,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb5 (Nat.le_of_lt_succ u1),hc10 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e4 : 11 ≤ m.c ∨ 7 ≤ m.d := by
    by_contra! hh
    obtain ⟨u2,u3⟩ := hh
    exact h.exclude 48 ⟨0,0,619751,761133⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc10 (Nat.le_of_lt_succ u2),hd6 (Nat.le_of_lt_succ u3)⟩
  have e5 : 12 ≤ m.c ∨ 5 ≤ m.d := by
    by_contra! hh
    obtain ⟨u2,u3⟩ := hh
    exact h.exclude 82 ⟨0,0,582711,835204⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc11 (Nat.le_of_lt_succ u2),hd4 (Nat.le_of_lt_succ u3)⟩
  have e6 : 7 ≤ m.b ∨ 10 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 669 ⟨0,764184,656791,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb6 (Nat.le_of_lt_succ u1),hc9 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e7 : 8 ≤ m.b ∨ 8 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 55 ⟨0,727136,730848,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb7 (Nat.le_of_lt_succ u1),hc7 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e8 : 9 ≤ m.b ∨ 7 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 60 ⟨0,690115,767882,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb8 (Nat.le_of_lt_succ u1),hc6 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e9 : 10 ≤ m.b ∨ 6 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 43 ⟨0,653077,804914,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb9 (Nat.le_of_lt_succ u1),hc5 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e10 : 7 ≤ m.a ∨ 9 ≤ m.d := by
    by_contra! hh
    obtain ⟨u0,u3⟩ := hh
    exact h.exclude 16 ⟨754233,0,0,687062⟩ (by decide +kernel)
      ⟨ha6 (Nat.le_of_lt_succ u0),Nat.zero_le _,Nat.zero_le _,hd8 (Nat.le_of_lt_succ u3)⟩
  have e11 : 7 ≤ m.a ∨ 7 ≤ m.c := by
    by_contra! hh
    obtain ⟨u0,u2⟩ := hh
    exact h.exclude 2 ⟨754233,0,767882,0⟩ (by decide +kernel)
      ⟨ha6 (Nat.le_of_lt_succ u0),Nat.zero_le _,hc6 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e12 : 8 ≤ m.a ∨ 6 ≤ m.c := by
    by_contra! hh
    obtain ⟨u0,u2⟩ := hh
    exact h.exclude 39 ⟨717190,0,804914,0⟩ (by decide +kernel)
      ⟨ha7 (Nat.le_of_lt_succ u0),Nat.zero_le _,hc5 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e14 : 9 ≤ m.a ∨ 8 ≤ m.b := by
    by_contra! hh
    obtain ⟨u0,u1⟩ := hh
    exact h.exclude 696 ⟨680162,727136,0,0⟩ (by decide +kernel)
      ⟨ha8 (Nat.le_of_lt_succ u0),hb7 (Nat.le_of_lt_succ u1),Nat.zero_le _,Nat.zero_le _⟩
  have e15 : 10 ≤ m.a ∨ 6 ≤ m.b ∨ 5 ≤ m.d := by
    by_contra! hh
    obtain ⟨u0,u1,u3⟩ := hh
    exact h.exclude 161 ⟨643078,801224,0,835204⟩ (by decide +kernel)
      ⟨ha9 (Nat.le_of_lt_succ u0),hb5 (Nat.le_of_lt_succ u1),Nat.zero_le _,hd4 (Nat.le_of_lt_succ u3)⟩
  clear * - h₁ _h₂ la lb lc ld e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e14 e15
  simp only [Orders,Quad.LE]
  rcases e4 with v0|v0
  · rcases e5 with v1|v1
    · rcases e14 with v2|v2
      · rcases e15 with v3|v3|v3
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨v3,lb,v1,ld⟩))))))))
        · exfalso
          clear * - h₁ v2 v3 v1 ld
          omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v2,lb,le_trans (by decide : 11 ≤ 12) v1,v3⟩))))))
      · exfalso
        clear * - h₁ la v2 v1 ld
        omega
    · rcases e14 with v2|v2
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v2,lb,v0,v1⟩))))))
      · exfalso
        clear * - h₁ la v2 v0 v1
        omega
  · rcases e7 with v1|v1
    · rcases e2 with v2|v2
      · rcases e10 with v3|v3
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v3,v1,v2,v0⟩)))
        · exact Or.inl ⟨la,v1,v2,v3⟩
      · rcases e11 with v3|v3
        · rcases e8 with v4|v4
          · rcases e0 with v5|v5
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v3,v4,v5,v2⟩))))
            · rcases e9 with v6|v6
              · rcases e12 with v7|v7
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v7,v6,lc,v5⟩)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v3,le_trans (by decide : 9 ≤ 10) v6,v7,le_trans (by decide : 8 ≤ 9) v5⟩))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v3,v4,v6,le_trans (by decide : 8 ≤ 9) v5⟩))))
          · exact Or.inr (Or.inr (Or.inl ⟨v3,v1,v4,v2⟩))
        · rcases e10 with v4|v4
          · exact Or.inr (Or.inr (Or.inl ⟨v4,v1,v3,v2⟩))
          · rcases e1 with v5|v5
            · exact Or.inr (Or.inl ⟨v5,v1,v3,v4⟩)
            · exact Or.inl ⟨la,v1,v5,v4⟩
    · rcases e14 with v2|v2
      · rcases e3 with v3|v3
        · rcases e6 with v4|v4
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v2,v4,v1,v0⟩)))))))
          · exfalso
            clear * - h₁ v2 v3 v4 v0
            omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v2,lb,v3,le_trans (by decide : 5 ≤ 7) v0⟩))))))
      · rcases e10 with v3|v3
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v3,v2,v1,v0⟩)))
        · exact Or.inl ⟨la,v2,v1,v3⟩

end Erdos699.Peaks.Eight.Quint.Geo.High.Extended
