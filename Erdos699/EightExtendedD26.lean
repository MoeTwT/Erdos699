module

public import Erdos699.EightExtendedData
public import Erdos699.EightExtendedOrders
import Mathlib.Tactic.ClearExcept

/-! # Occupied section orders in degree 26 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Extended
open Nine
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000

theorem Data.degree26 {x m : Quad} (h : Data 26 x m)
    (h₁ : 33*m.a + 77*m.b + 91*m.c + 58*m.d ≤ 76*26)
    (_h₂ : 55*m.a + 116*m.b + 110*m.c + 101*m.d ≤ 116*26)
    (hprice9 : x.a < 784201 ∨ x.d < 675701) : Orders 26 m := by
  have ha4 : m.a ≤ 4 → 822657 ≤ x.a :=
    h.ca.lower 4 822657 [(1993,326,163608),(1685,282,167401),(1385,236,170448),(1191,206,173023),(1090,191,175294),(959,170,177341)] (by decide +kernel)
  have ha5 : m.a ≤ 5 → 784201 ≤ x.a :=
    h.ca.lower 5 784201 [(1999,404,202137),(1647,339,205872),(1398,292,208920),(1225,259,211486),(1067,228,213749),(992,214,215797)] (by decide +kernel)
  have ha6 : m.a ≤ 6 → 745725 ≤ x.a :=
    h.ca.lower 6 745725 [(2000,481,240535),(1707,417,244330),(1399,346,247370),(1344,336,250053),(1047,264,252216),(1011,257,254273)] (by decide +kernel)
  have ha7 : m.a ≤ 7 → 707269 ≤ x.a :=
    h.ca.lower 7 707269 [(1993,556,279012),(1733,490,282788),(1473,421,285859),(1193,344,288408),(1108,322,290677),(1008,295,292729)] (by decide +kernel)
  have ha8 : m.a ≤ 8 → 668760 ≤ x.a :=
    h.ca.lower 8 668760 [(1991,632,317464),(1650,530,321255),(1394,452,324297),(1175,384,326869),(1094,360,329132),(921,305,331238)] (by decide +kernel)
  have ha9 : m.a ≤ 9 → 630360 ≤ x.a :=
    h.ca.lower 9 630360 [(1995,710,355925),(1696,610,359712),(1373,498,362761),(1221,446,365332),(1072,394,367603),(966,357,369638)] (by decide +kernel)
  have hb4 : m.b ≤ 4 → 832597 ≤ x.b :=
    h.cb.lower 4 832597 [(1993,326,163608),(1685,282,167401)] (by decide +kernel)
  have hb5 : m.b ≤ 5 → 794126 ≤ x.b :=
    h.cb.lower 5 794126 [(1999,404,202137),(1647,339,205872)] (by decide +kernel)
  have hb6 : m.b ≤ 6 → 755668 ≤ x.b :=
    h.cb.lower 6 755668 [(2000,481,240535),(1707,417,244330)] (by decide +kernel)
  have hb7 : m.b ≤ 7 → 717210 ≤ x.b :=
    h.cb.lower 7 717210 [(1993,556,279012),(1733,490,282788)] (by decide +kernel)
  have hb8 : m.b ≤ 8 → 678743 ≤ x.b :=
    h.cb.lower 8 678743 [(1991,632,317464),(1650,530,321255)] (by decide +kernel)
  have hb9 : m.b ≤ 9 → 640286 ≤ x.b :=
    h.cb.lower 9 640286 [(1995,710,355925),(1696,610,359712)] (by decide +kernel)
  have hc4 : m.c ≤ 4 → 836390 ≤ x.c :=
    h.cc.lower 4 836390 [(1993,326,163608)] (by decide +kernel)
  have hc5 : m.c ≤ 5 → 797861 ≤ x.c :=
    h.cc.lower 5 797861 [(1999,404,202137)] (by decide +kernel)
  have hc6 : m.c ≤ 6 → 759463 ≤ x.c :=
    h.cc.lower 6 759463 [(2000,481,240535)] (by decide +kernel)
  have hc7 : m.c ≤ 7 → 720986 ≤ x.c :=
    h.cc.lower 7 720986 [(1993,556,279012)] (by decide +kernel)
  have hc9 : m.c ≤ 9 → 644073 ≤ x.c :=
    h.cc.lower 9 644073 [(1995,710,355925)] (by decide +kernel)
  have hc10 : m.c ≤ 10 → 605610 ≤ x.c :=
    h.cc.lower 10 605610 [(1983,782,394388)] (by decide +kernel)
  have hd3 : m.d ≤ 3 → 868008 ≤ x.d :=
    h.cd.lower 3 868008 [(1998,250,125161),(1699,219,128941),(1387,183,131990)] (by decide +kernel)
  have hd4 : m.d ≤ 4 → 829550 ≤ x.d :=
    h.cd.lower 4 829550 [(1993,326,163608),(1685,282,167401),(1385,236,170448)] (by decide +kernel)
  have hd5 : m.d ≤ 5 → 791078 ≤ x.d :=
    h.cd.lower 5 791078 [(1999,404,202137),(1647,339,205872),(1398,292,208920)] (by decide +kernel)
  have hd6 : m.d ≤ 6 → 752628 ≤ x.d :=
    h.cd.lower 6 752628 [(2000,481,240535),(1707,417,244330),(1399,346,247370)] (by decide +kernel)
  have hd7 : m.d ≤ 7 → 714139 ≤ x.d :=
    h.cd.lower 7 714139 [(1993,556,279012),(1733,490,282788),(1473,421,285859)] (by decide +kernel)
  have hd8 : m.d ≤ 8 → 675701 ≤ x.d :=
    h.cd.lower 8 675701 [(1991,632,317464),(1650,530,321255),(1394,452,324297)] (by decide +kernel)
  have la : 5 ≤ m.a := by
    by_contra! hm
    exact (show 800899 < 822657 by decide).not_ge
      ((ha4 (by omega)).trans h.hx.1)
  have lb : 5 ≤ m.b := by
    by_contra! hm
    exact (show 820199 < 832597 by decide).not_ge
      ((hb4 (by omega)).trans h.hx.2.1)
  have lc : 5 ≤ m.c := by
    by_contra! hm
    exact (show 833899 < 836390 by decide).not_ge
      ((hc4 (by omega)).trans h.hx.2.2.1)
  have ld : 4 ≤ m.d := by
    by_contra! hm
    exact (show 844599 < 868008 by decide).not_ge
      ((hd3 (by omega)).trans h.hx.2.2.2)
  have e0 : 6 ≤ m.c ∨ 9 ≤ m.d := by
    by_contra! hh
    obtain ⟨u2,u3⟩ := hh
    exact h.exclude 28 ⟨0,0,797861,675701⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc5 (Nat.le_of_lt_succ u2),hd8 (Nat.le_of_lt_succ u3)⟩
  have e1 : 6 ≤ m.a ∨ 9 ≤ m.d := by
    by_contra! hh
    obtain ⟨u0,u3⟩ := hh
    exact (hprice9.elim (fun u => u.not_ge (ha5 (Nat.le_of_lt_succ u0))) (fun u => u.not_ge (hd8 (Nat.le_of_lt_succ u3))))
  have e2 : 7 ≤ m.c ∨ 8 ≤ m.d := by
    by_contra! hh
    obtain ⟨u2,u3⟩ := hh
    exact h.exclude 636 ⟨0,0,759463,714139⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc6 (Nat.le_of_lt_succ u2),hd7 (Nat.le_of_lt_succ u3)⟩
  have e3 : 6 ≤ m.a ∨ 8 ≤ m.c := by
    by_contra! hh
    obtain ⟨u0,u2⟩ := hh
    exact h.exclude 650 ⟨784201,0,720986,0⟩ (by decide +kernel)
      ⟨ha5 (Nat.le_of_lt_succ u0),Nat.zero_le _,hc7 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e4 : 10 ≤ m.c ∨ 7 ≤ m.d := by
    by_contra! hh
    obtain ⟨u2,u3⟩ := hh
    exact h.exclude 48 ⟨0,0,644073,752628⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc9 (Nat.le_of_lt_succ u2),hd6 (Nat.le_of_lt_succ u3)⟩
  have e5 : 11 ≤ m.c ∨ 6 ≤ m.d := by
    by_contra! hh
    obtain ⟨u2,u3⟩ := hh
    exact h.exclude 54 ⟨0,0,605610,791078⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc10 (Nat.le_of_lt_succ u2),hd5 (Nat.le_of_lt_succ u3)⟩
  have e6 : 7 ≤ m.b ∨ 10 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 669 ⟨0,755668,644073,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb6 (Nat.le_of_lt_succ u1),hc9 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e7 : 8 ≤ m.b ∨ 8 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 55 ⟨0,717210,720986,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb7 (Nat.le_of_lt_succ u1),hc7 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e8 : 9 ≤ m.b ∨ 7 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 60 ⟨0,678743,759463,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb8 (Nat.le_of_lt_succ u1),hc6 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e9 : 10 ≤ m.b ∨ 6 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 43 ⟨0,640286,797861,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb9 (Nat.le_of_lt_succ u1),hc5 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e10 : 7 ≤ m.a ∨ 8 ≤ m.d := by
    by_contra! hh
    obtain ⟨u0,u3⟩ := hh
    exact h.exclude 16 ⟨745725,0,0,714139⟩ (by decide +kernel)
      ⟨ha6 (Nat.le_of_lt_succ u0),Nat.zero_le _,Nat.zero_le _,hd7 (Nat.le_of_lt_succ u3)⟩
  have e11 : 7 ≤ m.a ∨ 7 ≤ m.c := by
    by_contra! hh
    obtain ⟨u0,u2⟩ := hh
    exact h.exclude 11 ⟨745725,0,759463,0⟩ (by decide +kernel)
      ⟨ha6 (Nat.le_of_lt_succ u0),Nat.zero_le _,hc6 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e12 : 8 ≤ m.a ∨ 8 ≤ m.b := by
    by_contra! hh
    obtain ⟨u0,u1⟩ := hh
    exact h.exclude 57 ⟨707269,717210,0,0⟩ (by decide +kernel)
      ⟨ha7 (Nat.le_of_lt_succ u0),hb7 (Nat.le_of_lt_succ u1),Nat.zero_le _,Nat.zero_le _⟩
  have e13 : 9 ≤ m.a ∨ 7 ≤ m.b := by
    by_contra! hh
    obtain ⟨u0,u1⟩ := hh
    exact h.exclude 78 ⟨668760,755668,0,0⟩ (by decide +kernel)
      ⟨ha8 (Nat.le_of_lt_succ u0),hb6 (Nat.le_of_lt_succ u1),Nat.zero_le _,Nat.zero_le _⟩
  have e14 : 10 ≤ m.a ∨ 6 ≤ m.b ∨ 5 ≤ m.d := by
    by_contra! hh
    obtain ⟨u0,u1,u3⟩ := hh
    exact h.exclude 161 ⟨630360,794126,0,829550⟩ (by decide +kernel)
      ⟨ha9 (Nat.le_of_lt_succ u0),hb5 (Nat.le_of_lt_succ u1),Nat.zero_le _,hd4 (Nat.le_of_lt_succ u3)⟩
  clear * - h₁ _h₂ la lb lc ld e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  simp only [Orders,Quad.LE]
  rcases e4 with v0|v0
  · rcases e13 with v1|v1
    · rcases e5 with v2|v2
      · rcases e14 with v3|v3|v3
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨v3,lb,v2,ld⟩))))))
        · exfalso
          clear * - h₁ v1 v3 v2 ld
          omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v1,lb,v2,v3⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v1,lb,v0,v2⟩))))
    · rcases e10 with v2|v2
      · rcases e5 with v3|v3
        · exfalso
          clear * - h₁ v2 v1 v3 ld
          omega
        · exfalso
          clear * - h₁ v2 v1 v0 v3
          omega
      · exfalso
        clear * - h₁ la v1 v0 v2
        omega
  · rcases e6 with v1|v1
    · rcases e7 with v2|v2
      · rcases e11 with v3|v3
        · rcases e2 with v4|v4
          · exact Or.inr (Or.inl ⟨v3,v2,v4,v0⟩)
          · rcases e8 with v5|v5
            · rcases e0 with v6|v6
              · exact Or.inr (Or.inr (Or.inl ⟨v3,v5,v6,v4⟩))
              · rcases e9 with v7|v7
                · exfalso
                  clear * - h₁ v3 v7 lc v6
                  omega
                · exact Or.inr (Or.inr (Or.inl ⟨v3,v5,v7,le_trans (by decide : 8 ≤ 9) v6⟩))
            · exact Or.inl ⟨le_trans (by decide : 6 ≤ 7) v3,v2,v5,v4⟩
        · rcases e1 with v4|v4
          · rcases e10 with v5|v5
            · exact Or.inr (Or.inl ⟨v5,v2,v3,v0⟩)
            · exact Or.inl ⟨v4,v2,v3,v5⟩
          · rcases e3 with v5|v5
            · exact Or.inl ⟨v5,v2,v3,le_trans (by decide : 8 ≤ 9) v4⟩
            · exfalso
              clear * - h₁ la v2 v5 v4
              omega
      · rcases e12 with v3|v3
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v3,v1,v2,v0⟩)))
        · rcases e1 with v4|v4
          · rcases e10 with v5|v5
            · exact Or.inr (Or.inl ⟨v5,v3,le_trans (by decide : 7 ≤ 8) v2,v0⟩)
            · exact Or.inl ⟨v4,v3,le_trans (by decide : 7 ≤ 8) v2,v5⟩
          · exfalso
            clear * - h₁ la v3 v2 v4
            omega
    · rcases e13 with v2|v2
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v2,lb,v1,le_trans (by decide : 6 ≤ 7) v0⟩))))
      · exfalso
        clear * - h₁ la v2 v1 v0
        omega

end Erdos699.Peaks.Eight.Quint.Geo.High.Extended
