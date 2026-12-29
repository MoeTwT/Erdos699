module

public import Erdos699.EightExtendedData
public import Erdos699.EightExtendedOrders
import Mathlib.Tactic.ClearExcept

/-! # Occupied section orders in degree 25 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Extended
open Nine
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000

theorem Data.degree25 {x m : Quad} (h : Data 25 x m)
    (h₁ : 33*m.a + 77*m.b + 91*m.c + 58*m.d ≤ 76*25)
    (_h₂ : 55*m.a + 116*m.b + 110*m.c + 101*m.d ≤ 116*25) : Orders 25 m := by
  have ha4 : m.a ≤ 4 → 816573 ≤ x.a :=
    h.ca.lower 4 816573 [(1998,339,169705),(1614,280,173526),(1371,242,176565),(1156,207,179127),(976,177,181425),(949,174,183425)] (by decide +kernel)
  have ha5 : m.a ≤ 5 → 776554 ≤ x.a :=
    h.ca.lower 5 776554 [(1989,417,209689),(1602,342,213527),(1344,291,216570),(1164,255,219133),(994,220,221399),(967,216,223444)] (by decide +kernel)
  have ha6 : m.a ≤ 6 → 736551 ≤ x.a :=
    h.ca.lower 6 736551 [(1878,469,249772),(1653,419,253521),(1380,354,256573),(1158,300,259128),(1060,277,261387),(972,256,263447)] (by decide +kernel)
  have ha7 : m.a ≤ 7 → 696563 ≤ x.a :=
    h.ca.lower 7 696563 [(1999,579,289680),(1656,486,293521),(1349,400,296568),(1177,352,299125),(1052,317,301398),(923,280,303435)] (by decide +kernel)
  have hb4 : m.b ≤ 4 → 826472 ≤ x.b :=
    h.cb.lower 4 826472 [(1998,339,169705),(1614,280,173526)] (by decide +kernel)
  have hb5 : m.b ≤ 5 → 786471 ≤ x.b :=
    h.cb.lower 5 786471 [(1989,417,209689),(1602,342,213527)] (by decide +kernel)
  have hb6 : m.b ≤ 6 → 746477 ≤ x.b :=
    h.cb.lower 6 746477 [(1878,469,249772),(1653,419,253521)] (by decide +kernel)
  have hb7 : m.b ≤ 7 → 706477 ≤ x.b :=
    h.cb.lower 7 706477 [(1999,579,289680),(1656,486,293521)] (by decide +kernel)
  have hb8 : m.b ≤ 8 → 666437 ≤ x.b :=
    h.cb.lower 8 666437 [(1987,655,329678),(1772,591,333561)] (by decide +kernel)
  have hc3 : m.c ≤ 3 → 870333 ≤ x.c :=
    h.cc.lower 3 870333 [(1998,259,129665)] (by decide +kernel)
  have hc4 : m.c ≤ 4 → 830293 ≤ x.c :=
    h.cc.lower 4 830293 [(1998,339,169705)] (by decide +kernel)
  have hc5 : m.c ≤ 5 → 790309 ≤ x.c :=
    h.cc.lower 5 790309 [(1989,417,209689)] (by decide +kernel)
  have hc6 : m.c ≤ 6 → 750226 ≤ x.c :=
    h.cc.lower 6 750226 [(1878,469,249772)] (by decide +kernel)
  have hc7 : m.c ≤ 7 → 710318 ≤ x.c :=
    h.cc.lower 7 710318 [(1999,579,289680)] (by decide +kernel)
  have hc9 : m.c ≤ 9 → 630320 ≤ x.c :=
    h.cc.lower 9 630320 [(1983,733,369678)] (by decide +kernel)
  have hc10 : m.c ≤ 10 → 590324 ≤ x.c :=
    h.cc.lower 10 590324 [(1992,816,409674)] (by decide +kernel)
  have hd3 : m.d ≤ 3 → 863421 ≤ x.d :=
    h.cd.lower 3 863421 [(1998,259,129665),(1693,226,133533),(1399,191,136577)] (by decide +kernel)
  have hd4 : m.d ≤ 4 → 823433 ≤ x.d :=
    h.cd.lower 4 823433 [(1998,339,169705),(1614,280,173526),(1371,242,176565)] (by decide +kernel)
  have hd6 : m.d ≤ 6 → 743425 ≤ x.d :=
    h.cd.lower 6 743425 [(1878,469,249772),(1653,419,253521),(1380,354,256573)] (by decide +kernel)
  have hd7 : m.d ≤ 7 → 703430 ≤ x.d :=
    h.cd.lower 7 703430 [(1999,579,289680),(1656,486,293521),(1349,400,296568)] (by decide +kernel)
  have hd8 : m.d ≤ 8 → 663429 ≤ x.d :=
    h.cd.lower 8 663429 [(1987,655,329678),(1772,591,333561),(1361,458,336569)] (by decide +kernel)
  have la : 5 ≤ m.a := by
    by_contra! hm
    exact (show 800899 < 816573 by decide).not_ge
      ((ha4 (by omega)).trans h.hx.1)
  have lb : 5 ≤ m.b := by
    by_contra! hm
    exact (show 820199 < 826472 by decide).not_ge
      ((hb4 (by omega)).trans h.hx.2.1)
  have lc : 4 ≤ m.c := by
    by_contra! hm
    exact (show 833899 < 870333 by decide).not_ge
      ((hc3 (by omega)).trans h.hx.2.2.1)
  have ld : 4 ≤ m.d := by
    by_contra! hm
    exact (show 844599 < 863421 by decide).not_ge
      ((hd3 (by omega)).trans h.hx.2.2.2)
  have e0 : 5 ≤ m.c ∨ 9 ≤ m.d := by
    by_contra! hh
    obtain ⟨u2,u3⟩ := hh
    exact h.exclude 22 ⟨0,0,830293,663429⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc4 (Nat.le_of_lt_succ u2),hd8 (Nat.le_of_lt_succ u3)⟩
  have e1 : 6 ≤ m.a ∨ 7 ≤ m.c := by
    by_contra! hh
    obtain ⟨u0,u2⟩ := hh
    exact h.exclude 2 ⟨776554,0,750226,0⟩ (by decide +kernel)
      ⟨ha5 (Nat.le_of_lt_succ u0),Nat.zero_le _,hc6 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e2 : 7 ≤ m.c ∨ 8 ≤ m.d := by
    by_contra! hh
    obtain ⟨u2,u3⟩ := hh
    exact h.exclude 700 ⟨0,0,750226,703430⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc6 (Nat.le_of_lt_succ u2),hd7 (Nat.le_of_lt_succ u3)⟩
  have e3 : 6 ≤ m.b ∨ 10 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 669 ⟨0,786471,630320,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb5 (Nat.le_of_lt_succ u1),hc9 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e4 : 10 ≤ m.c ∨ 7 ≤ m.d := by
    by_contra! hh
    obtain ⟨u2,u3⟩ := hh
    exact h.exclude 48 ⟨0,0,630320,743425⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc9 (Nat.le_of_lt_succ u2),hd6 (Nat.le_of_lt_succ u3)⟩
  have e5 : 11 ≤ m.c ∨ 5 ≤ m.d := by
    by_contra! hh
    obtain ⟨u2,u3⟩ := hh
    exact h.exclude 83 ⟨0,0,590324,823433⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc10 (Nat.le_of_lt_succ u2),hd4 (Nat.le_of_lt_succ u3)⟩
  have e6 : 7 ≤ m.b ∨ 8 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 41 ⟨0,746477,710318,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb6 (Nat.le_of_lt_succ u1),hc7 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e7 : 6 ≤ m.a ∨ 8 ≤ m.b := by
    by_contra! hh
    obtain ⟨u0,u1⟩ := hh
    exact h.exclude 268 ⟨776554,706477,0,0⟩ (by decide +kernel)
      ⟨ha5 (Nat.le_of_lt_succ u0),hb7 (Nat.le_of_lt_succ u1),Nat.zero_le _,Nat.zero_le _⟩
  have e8 : 8 ≤ m.b ∨ 7 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 55 ⟨0,706477,750226,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb7 (Nat.le_of_lt_succ u1),hc6 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e9 : 9 ≤ m.b ∨ 6 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 47 ⟨0,666437,790309,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb8 (Nat.le_of_lt_succ u1),hc5 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e10 : 7 ≤ m.a ∨ 8 ≤ m.d := by
    by_contra! hh
    obtain ⟨u0,u3⟩ := hh
    exact h.exclude 16 ⟨736551,0,0,703430⟩ (by decide +kernel)
      ⟨ha6 (Nat.le_of_lt_succ u0),Nat.zero_le _,Nat.zero_le _,hd7 (Nat.le_of_lt_succ u3)⟩
  have e11 : 7 ≤ m.a ∨ 6 ≤ m.c := by
    by_contra! hh
    obtain ⟨u0,u2⟩ := hh
    exact h.exclude 11 ⟨736551,0,790309,0⟩ (by decide +kernel)
      ⟨ha6 (Nat.le_of_lt_succ u0),Nat.zero_le _,hc5 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e12 : 8 ≤ m.a ∨ 5 ≤ m.c := by
    by_contra! hh
    obtain ⟨u0,u2⟩ := hh
    exact h.exclude 33 ⟨696563,0,830293,0⟩ (by decide +kernel)
      ⟨ha7 (Nat.le_of_lt_succ u0),Nat.zero_le _,hc4 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e13 : 8 ≤ m.a ∨ 7 ≤ m.b := by
    by_contra! hh
    obtain ⟨u0,u1⟩ := hh
    exact h.exclude 57 ⟨696563,746477,0,0⟩ (by decide +kernel)
      ⟨ha7 (Nat.le_of_lt_succ u0),hb6 (Nat.le_of_lt_succ u1),Nat.zero_le _,Nat.zero_le _⟩
  clear * - h₁ _h₂ la lb lc ld e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
  simp only [Orders,Quad.LE]
  rcases e4 with v0|v0
  · rcases e5 with v1|v1
    · rcases e13 with v2|v2
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v2,lb,v1,ld⟩))))))
      · exfalso
        clear * - h₁ la v2 v1 ld
        omega
    · rcases e13 with v2|v2
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v2,lb,v0,v1⟩)))))
      · exfalso
        clear * - h₁ la v2 v0 v1
        omega
  · rcases e8 with v1|v1
    · rcases e2 with v2|v2
      · rcases e10 with v3|v3
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v3,le_trans (by decide : 7 ≤ 8) v1,v2,v0⟩)))
        · exact Or.inl ⟨la,v1,v2,v3⟩
      · rcases e1 with v3|v3
        · rcases e9 with v4|v4
          · rcases e11 with v5|v5
            · rcases e0 with v6|v6
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v5,v4,v6,v2⟩))))
              · rcases e12 with v7|v7
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨v7,v4,lc,v6⟩))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v5,v4,v7,le_trans (by decide : 8 ≤ 9) v6⟩))))
            · exact Or.inr (Or.inr (Or.inl ⟨v3,le_trans (by decide : 8 ≤ 9) v4,v5,v2⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨v3,v1,v4,v2⟩))
        · exact Or.inl ⟨la,v1,v3,v2⟩
    · rcases e13 with v2|v2
      · rcases e3 with v3|v3
        · rcases e6 with v4|v4
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨le_trans (by decide : 7 ≤ 8) v2,v4,v1,v0⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v2,v3,v4,v0⟩)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v2,lb,v3,le_trans (by decide : 5 ≤ 7) v0⟩)))))
      · rcases e10 with v3|v3
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v3,v2,v1,v0⟩)))
        · rcases e7 with v4|v4
          · exact Or.inr (Or.inl ⟨v4,v2,v1,v3⟩)
          · exact Or.inl ⟨la,v4,v1,v3⟩

end Erdos699.Peaks.Eight.Quint.Geo.High.Extended
