module

public import Erdos699.EightExtendedData
public import Erdos699.EightExtendedOrders
import Mathlib.Tactic.ClearExcept

/-! # Occupied section orders in degree 23 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Extended
open Nine
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000

theorem Data.degree23 {x m : Quad} (h : Data 23 x m)
    (h₁ : 33*m.a + 77*m.b + 91*m.c + 58*m.d ≤ 76*23)
    (_h₂ : 55*m.a + 116*m.b + 110*m.c + 101*m.d ≤ 116*23)
    (hc32 : x.c < 729595 ∨ x.d < 722657) : Orders 23 m := by
  have ha4 : m.a ≤ 4 → 802781 ≤ x.a :=
    h.ca.lower 4 802781 [(1990,365,183453),(1436,269,187375),(1161,221,190414),(1068,206,192950),(984,192,195194),(837,165,197217)] (by decide +kernel)
  have ha5 : m.a ≤ 5 → 759305 ≤ x.a :=
    h.ca.lower 5 759305 [(1948,442,226936),(1590,367,230862),(1189,278,233869),(1062,251,236413),(964,230,238662),(852,205,240693)] (by decide +kernel)
  have ha6 : m.a ≤ 6 → 715827 ≤ x.a :=
    h.ca.lower 6 715827 [(1964,531,270403),(1473,404,274318),(1237,343,277341),(1022,286,279912),(982,277,282149),(880,250,284171)] (by decide +kernel)
  have ha7 : m.a ≤ 7 → 672350 ≤ x.a :=
    h.ca.lower 7 672350 [(1985,623,313890),(1476,469,317799),(1247,400,320826),(1064,344,323375),(986,321,325629),(867,284,327648)] (by decide +kernel)
  have hb3 : m.b ≤ 3 → 856114 ≤ x.b :=
    h.cb.lower 3 856114 [(1958,274,139975),(1460,210,143884)] (by decide +kernel)
  have hb4 : m.b ≤ 4 → 812623 ≤ x.b :=
    h.cb.lower 4 812623 [(1990,365,183453),(1436,269,187375)] (by decide +kernel)
  have hb5 : m.b ≤ 5 → 769136 ≤ x.b :=
    h.cb.lower 5 769136 [(1948,442,226936),(1590,367,230862)] (by decide +kernel)
  have hb6 : m.b ≤ 6 → 725680 ≤ x.b :=
    h.cb.lower 6 725680 [(1964,531,270403),(1473,404,274318)] (by decide +kernel)
  have hb7 : m.b ≤ 7 → 682199 ≤ x.b :=
    h.cb.lower 7 682199 [(1985,623,313890),(1476,469,317799)] (by decide +kernel)
  have hc3 : m.c ≤ 3 → 860023 ≤ x.c :=
    h.cc.lower 3 860023 [(1958,274,139975)] (by decide +kernel)
  have hc4 : m.c ≤ 4 → 816545 ≤ x.c :=
    h.cc.lower 4 816545 [(1990,365,183453)] (by decide +kernel)
  have hc5 : m.c ≤ 5 → 773062 ≤ x.c :=
    h.cc.lower 5 773062 [(1948,442,226936)] (by decide +kernel)
  have hc6 : m.c ≤ 6 → 729595 ≤ x.c :=
    h.cc.lower 6 729595 [(1964,531,270403)] (by decide +kernel)
  have hc8 : m.c ≤ 8 → 642640 ≤ x.c :=
    h.cc.lower 8 642640 [(1987,710,357358)] (by decide +kernel)
  have hc9 : m.c ≤ 9 → 599161 ≤ x.c :=
    h.cc.lower 9 599161 [(1996,800,400837)] (by decide +kernel)
  have hd3 : m.d ≤ 3 → 853079 ≤ x.d :=
    h.cd.lower 3 853079 [(1958,274,139975),(1460,210,143884),(1178,173,146919)] (by decide +kernel)
  have hd4 : m.d ≤ 4 → 809584 ≤ x.d :=
    h.cd.lower 4 809584 [(1990,365,183453),(1436,269,187375),(1161,221,190414)] (by decide +kernel)
  have hd5 : m.d ≤ 5 → 766129 ≤ x.d :=
    h.cd.lower 5 766129 [(1948,442,226936),(1590,367,230862),(1189,278,233869)] (by decide +kernel)
  have hd6 : m.d ≤ 6 → 722657 ≤ x.d :=
    h.cd.lower 6 722657 [(1964,531,270403),(1473,404,274318),(1237,343,277341)] (by decide +kernel)
  have hd7 : m.d ≤ 7 → 679172 ≤ x.d :=
    h.cd.lower 7 679172 [(1985,623,313890),(1476,469,317799),(1247,400,320826)] (by decide +kernel)
  have la : 5 ≤ m.a := by
    by_contra! hm
    exact (show 800899 < 802781 by decide).not_ge
      ((ha4 (by omega)).trans h.hx.1)
  have lb : 4 ≤ m.b := by
    by_contra! hm
    exact (show 820199 < 856114 by decide).not_ge
      ((hb3 (by omega)).trans h.hx.2.1)
  have lc : 4 ≤ m.c := by
    by_contra! hm
    exact (show 833899 < 860023 by decide).not_ge
      ((hc3 (by omega)).trans h.hx.2.2.1)
  have ld : 4 ≤ m.d := by
    by_contra! hm
    exact (show 844599 < 853079 by decide).not_ge
      ((hd3 (by omega)).trans h.hx.2.2.2)
  have e0 : 5 ≤ m.c ∨ 8 ≤ m.d := by
    by_contra! hh
    obtain ⟨u2,u3⟩ := hh
    exact h.exclude 22 ⟨0,0,816545,679172⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc4 (Nat.le_of_lt_succ u2),hd7 (Nat.le_of_lt_succ u3)⟩
  have e1 : 6 ≤ m.a ∨ 8 ≤ m.d := by
    by_contra! hh
    obtain ⟨u0,u3⟩ := hh
    exact h.exclude 58 ⟨759305,0,0,679172⟩ (by decide +kernel)
      ⟨ha5 (Nat.le_of_lt_succ u0),Nat.zero_le _,Nat.zero_le _,hd7 (Nat.le_of_lt_succ u3)⟩
  have e2 : 6 ≤ m.a ∨ 6 ≤ m.c := by
    by_contra! hh
    obtain ⟨u0,u2⟩ := hh
    exact h.exclude 2 ⟨759305,0,773062,0⟩ (by decide +kernel)
      ⟨ha5 (Nat.le_of_lt_succ u0),Nat.zero_le _,hc5 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e3 : 7 ≤ m.c ∨ 7 ≤ m.d := by
    by_contra! hh
    obtain ⟨u2,u3⟩ := hh
    exact (hc32.elim (fun u => u.not_ge (hc6 (Nat.le_of_lt_succ u2))) (fun u => u.not_ge (hd6 (Nat.le_of_lt_succ u3))))
  have e4 : 9 ≤ m.c ∨ 6 ≤ m.d := by
    by_contra! hh
    obtain ⟨u2,u3⟩ := hh
    exact h.exclude 48 ⟨0,0,642640,766129⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc8 (Nat.le_of_lt_succ u2),hd5 (Nat.le_of_lt_succ u3)⟩
  have e5 : 5 ≤ m.b ∨ 10 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 30 ⟨0,812623,599161,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb4 (Nat.le_of_lt_succ u1),hc9 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e6 : 10 ≤ m.c ∨ 5 ≤ m.d := by
    by_contra! hh
    obtain ⟨u2,u3⟩ := hh
    exact h.exclude 83 ⟨0,0,599161,809584⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc9 (Nat.le_of_lt_succ u2),hd4 (Nat.le_of_lt_succ u3)⟩
  have e7 : 6 ≤ m.b ∨ 9 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 669 ⟨0,769136,642640,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb5 (Nat.le_of_lt_succ u1),hc8 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e8 : 7 ≤ m.b ∨ 7 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 55 ⟨0,725680,729595,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb6 (Nat.le_of_lt_succ u1),hc6 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e9 : 8 ≤ m.b ∨ 6 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 60 ⟨0,682199,773062,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb7 (Nat.le_of_lt_succ u1),hc5 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e10 : 7 ≤ m.a ∨ 5 ≤ m.c := by
    by_contra! hh
    obtain ⟨u0,u2⟩ := hh
    exact h.exclude 37 ⟨715827,0,816545,0⟩ (by decide +kernel)
      ⟨ha6 (Nat.le_of_lt_succ u0),Nat.zero_le _,hc4 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e12 : 8 ≤ m.a ∨ 7 ≤ m.b := by
    by_contra! hh
    obtain ⟨u0,u1⟩ := hh
    exact h.exclude 696 ⟨672350,725680,0,0⟩ (by decide +kernel)
      ⟨ha7 (Nat.le_of_lt_succ u0),hb6 (Nat.le_of_lt_succ u1),Nat.zero_le _,Nat.zero_le _⟩
  clear * - h₁ _h₂ la lb lc ld e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e12
  simp only [Orders,Quad.LE]
  rcases e4 with v0|v0
  · rcases e12 with v1|v1
    · rcases e5 with v2|v2
      · rcases e6 with v3|v3
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v1,le_trans (by decide : 4 ≤ 5) v2,v3,ld⟩)))))
        · exfalso
          clear * - h₁ v1 v2 v0 v3
          omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v1,lb,v2,ld⟩)))))
    · exfalso
      clear * - h₁ la v1 v0 ld
      omega
  · rcases e8 with v1|v1
    · rcases e2 with v2|v2
      · rcases e3 with v3|v3
        · exact Or.inr (Or.inr (Or.inl ⟨v2,v1,v3,v0⟩))
        · rcases e9 with v4|v4
          · rcases e0 with v5|v5
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v2,v4,v5,v3⟩)))
            · rcases e10 with v6|v6
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v6,v4,lc,v5⟩))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v2,v4,v6,le_trans (by decide : 7 ≤ 8) v5⟩)))
          · exact Or.inr (Or.inl ⟨v2,v1,v4,v3⟩)
      · rcases e1 with v3|v3
        · rcases e3 with v4|v4
          · exact Or.inr (Or.inr (Or.inl ⟨v3,v1,v4,v0⟩))
          · exact Or.inr (Or.inl ⟨v3,v1,v2,v4⟩)
        · exact Or.inl ⟨la,v1,v2,v3⟩
    · rcases e12 with v2|v2
      · rcases e5 with v3|v3
        · rcases e7 with v4|v4
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨v2,v4,v1,v0⟩))))))
          · exfalso
            clear * - h₁ v2 v3 v4 v0
            omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v2,lb,v3,le_trans (by decide : 4 ≤ 6) v0⟩)))))
      · rcases e1 with v3|v3
        · exact Or.inr (Or.inr (Or.inl ⟨v3,v2,v1,v0⟩))
        · exact Or.inl ⟨la,v2,le_trans (by decide : 6 ≤ 7) v1,v3⟩

end Erdos699.Peaks.Eight.Quint.Geo.High.Extended
