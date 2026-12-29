module

public import Erdos699.EightExtendedData
public import Erdos699.EightExtendedOrders
import Mathlib.Tactic.ClearExcept

/-! # Occupied section orders in degree 22 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Extended
open Nine
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000

theorem Data.degree22 {x m : Quad} (h : Data 22 x m)
    (h₁ : 33*m.a + 77*m.b + 91*m.c + 58*m.d ≤ 76*22)
    (_h₂ : 55*m.a + 116*m.b + 110*m.c + 101*m.d ≤ 116*22) : Orders 22 m := by
  have ha3 : m.a ≤ 3 → 840402 ≤ x.a :=
    h.ca.lower 3 840402 [(1982,289,145848),(1416,212,149767),(1159,177,152779),(979,152,155332),(889,140,157560),(815,130,159596)] (by decide +kernel)
  have ha4 : m.a ≤ 4 → 794942 ≤ x.a :=
    h.ca.lower 4 794942 [(1992,381,191301),(1450,283,195221),(1216,241,198249),(1071,215,200813),(882,179,203028),(805,165,205056)] (by decide +kernel)
  have ha5 : m.a ≤ 5 → 749374 ≤ x.a :=
    h.ca.lower 5 749374 [(1939,459,236757),(1388,334,240685),(1178,287,243693),(979,241,246242),(946,235,248489),(914,229,250624)] (by decide +kernel)
  have ha6 : m.a ≤ 6 → 704030 ≤ x.a :=
    h.ca.lower 6 704030 [(1981,559,282217),(1496,428,286144),(1145,331,289145),(1039,303,291694),(878,258,293930),(801,237,295968)] (by decide +kernel)
  have ha7 : m.a ≤ 7 → 658596 ≤ x.a :=
    h.ca.lower 7 658596 [(1987,651,327665),(1496,496,331598),(1288,431,334682),(979,330,337151),(893,303,339385),(835,285,341402)] (by decide +kernel)
  have hb3 : m.b ≤ 3 → 850231 ≤ x.b :=
    h.cb.lower 3 850231 [(1982,289,145848),(1416,212,149767)] (by decide +kernel)
  have hb4 : m.b ≤ 4 → 804777 ≤ x.b :=
    h.cb.lower 4 804777 [(1992,381,191301),(1450,283,195221)] (by decide +kernel)
  have hb5 : m.b ≤ 5 → 759313 ≤ x.b :=
    h.cb.lower 5 759313 [(1939,459,236757),(1388,334,240685)] (by decide +kernel)
  have hb6 : m.b ≤ 6 → 713854 ≤ x.b :=
    h.cb.lower 6 713854 [(1981,559,282217),(1496,428,286144)] (by decide +kernel)
  have hb7 : m.b ≤ 7 → 668400 ≤ x.b :=
    h.cb.lower 7 668400 [(1987,651,327665),(1496,496,331598)] (by decide +kernel)
  have hc3 : m.c ≤ 3 → 854150 ≤ x.c :=
    h.cc.lower 3 854150 [(1982,289,145848)] (by decide +kernel)
  have hc4 : m.c ≤ 4 → 808697 ≤ x.c :=
    h.cc.lower 4 808697 [(1992,381,191301)] (by decide +kernel)
  have hc5 : m.c ≤ 5 → 763241 ≤ x.c :=
    h.cc.lower 5 763241 [(1939,459,236757)] (by decide +kernel)
  have hc6 : m.c ≤ 6 → 717781 ≤ x.c :=
    h.cc.lower 6 717781 [(1981,559,282217)] (by decide +kernel)
  have hc8 : m.c ≤ 8 → 626881 ≤ x.c :=
    h.cc.lower 8 626881 [(1954,729,373117)] (by decide +kernel)
  have hd3 : m.d ≤ 3 → 847219 ≤ x.d :=
    h.cd.lower 3 847219 [(1982,289,145848),(1416,212,149767),(1159,177,152779)] (by decide +kernel)
  have hd5 : m.d ≤ 5 → 756305 ≤ x.d :=
    h.cd.lower 5 756305 [(1939,459,236757),(1388,334,240685),(1178,287,243693)] (by decide +kernel)
  have hd6 : m.d ≤ 6 → 710853 ≤ x.d :=
    h.cd.lower 6 710853 [(1981,559,282217),(1496,428,286144),(1145,331,289145)] (by decide +kernel)
  have la : 4 ≤ m.a := by
    by_contra! hm
    exact (show 800899 < 840402 by decide).not_ge
      ((ha3 (by omega)).trans h.hx.1)
  have lb : 4 ≤ m.b := by
    by_contra! hm
    exact (show 820199 < 850231 by decide).not_ge
      ((hb3 (by omega)).trans h.hx.2.1)
  have lc : 4 ≤ m.c := by
    by_contra! hm
    exact (show 833899 < 854150 by decide).not_ge
      ((hc3 (by omega)).trans h.hx.2.2.1)
  have ld : 4 ≤ m.d := by
    by_contra! hm
    exact (show 844599 < 847219 by decide).not_ge
      ((hd3 (by omega)).trans h.hx.2.2.2)
  have e0 : 6 ≤ m.c ∨ 7 ≤ m.d := by
    by_contra! hh
    obtain ⟨u2,u3⟩ := hh
    exact h.exclude 636 ⟨0,0,763241,710853⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc5 (Nat.le_of_lt_succ u2),hd6 (Nat.le_of_lt_succ u3)⟩
  have e1 : 5 ≤ m.a ∨ 7 ≤ m.c := by
    by_contra! hh
    obtain ⟨u0,u2⟩ := hh
    exact h.exclude 13 ⟨794942,0,717781,0⟩ (by decide +kernel)
      ⟨ha4 (Nat.le_of_lt_succ u0),Nat.zero_le _,hc6 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e2 : 9 ≤ m.c ∨ 6 ≤ m.d := by
    by_contra! hh
    obtain ⟨u2,u3⟩ := hh
    exact h.exclude 48 ⟨0,0,626881,756305⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc8 (Nat.le_of_lt_succ u2),hd5 (Nat.le_of_lt_succ u3)⟩
  have e3 : 6 ≤ m.b ∨ 9 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 669 ⟨0,759313,626881,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb5 (Nat.le_of_lt_succ u1),hc8 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e4 : 7 ≤ m.b ∨ 7 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 55 ⟨0,713854,717781,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb6 (Nat.le_of_lt_succ u1),hc6 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e5 : 8 ≤ m.b ∨ 5 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 43 ⟨0,668400,808697,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb7 (Nat.le_of_lt_succ u1),hc4 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e6 : 6 ≤ m.a ∨ 7 ≤ m.d := by
    by_contra! hh
    obtain ⟨u0,u3⟩ := hh
    exact h.exclude 16 ⟨749374,0,0,710853⟩ (by decide +kernel)
      ⟨ha5 (Nat.le_of_lt_succ u0),Nat.zero_le _,Nat.zero_le _,hd6 (Nat.le_of_lt_succ u3)⟩
  have e7 : 6 ≤ m.a ∨ 6 ≤ m.c := by
    by_contra! hh
    obtain ⟨u0,u2⟩ := hh
    exact h.exclude 11 ⟨749374,0,763241,0⟩ (by decide +kernel)
      ⟨ha5 (Nat.le_of_lt_succ u0),Nat.zero_le _,hc5 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e8 : 7 ≤ m.a ∨ 7 ≤ m.b := by
    by_contra! hh
    obtain ⟨u0,u1⟩ := hh
    exact h.exclude 57 ⟨704030,713854,0,0⟩ (by decide +kernel)
      ⟨ha6 (Nat.le_of_lt_succ u0),hb6 (Nat.le_of_lt_succ u1),Nat.zero_le _,Nat.zero_le _⟩
  have e9 : 8 ≤ m.a ∨ 5 ≤ m.b := by
    by_contra! hh
    obtain ⟨u0,u1⟩ := hh
    exact h.exclude 446 ⟨658596,804777,0,0⟩ (by decide +kernel)
      ⟨ha7 (Nat.le_of_lt_succ u0),hb4 (Nat.le_of_lt_succ u1),Nat.zero_le _,Nat.zero_le _⟩
  clear * - h₁ _h₂ la lb lc ld e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  simp only [Orders,Quad.LE]
  rcases e2 with v0|v0
  · rcases e8 with v1|v1
    · rcases e9 with v2|v2
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨v2,lb,v0,ld⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v1,v2,v0,ld⟩))))
    · exfalso
      clear * - h₁ la v1 v0 ld
      omega
  · rcases e4 with v1|v1
    · rcases e7 with v2|v2
      · rcases e0 with v3|v3
        · exact Or.inr (Or.inr (Or.inl ⟨v2,v1,v3,v0⟩))
        · rcases e5 with v4|v4
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v2,v4,lc,v3⟩)))
          · exact Or.inr (Or.inl ⟨v2,v1,v4,v3⟩)
      · rcases e6 with v3|v3
        · exact Or.inr (Or.inr (Or.inl ⟨v3,v1,v2,v0⟩))
        · rcases e1 with v4|v4
          · exact Or.inl ⟨v4,v1,v2,v3⟩
          · exfalso
            clear * - h₁ la v1 v4 v3
            omega
    · rcases e8 with v2|v2
      · rcases e3 with v3|v3
        · exfalso
          clear * - h₁ v2 v3 v1 v0
          omega
        · exfalso
          clear * - h₁ v2 lb v3 v0
          omega
      · rcases e6 with v3|v3
        · exact Or.inr (Or.inr (Or.inl ⟨v3,v2,le_trans (by decide : 6 ≤ 7) v1,v0⟩))
        · exfalso
          clear * - h₁ la v2 v1 v3
          omega

end Erdos699.Peaks.Eight.Quint.Geo.High.Extended
