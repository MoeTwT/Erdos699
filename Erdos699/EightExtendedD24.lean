module

public import Erdos699.EightExtendedData
public import Erdos699.EightExtendedOrders
import Mathlib.Tactic.ClearExcept

/-! # Occupied section orders in degree 24 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Extended
open Nine
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000

theorem Data.degree24 {x m : Quad} (h : Data 24 x m)
    (h₁ : 33*m.a + 77*m.b + 91*m.c + 58*m.d ≤ 76*24)
    (_h₂ : 55*m.a + 116*m.b + 110*m.c + 101*m.d ≤ 116*24)
    (hc31 : x.c < 698709 ∨ x.d < 733439)
    (hc27 : x.b < 694846 ∨ x.c < 740405) : Orders 24 m := by
  have ha4 : m.a ≤ 4 → 809965 ≤ x.a :=
    h.ca.lower 4 809965 [(1986,350,176269),(1599,288,180157),(1245,228,183189),(1104,205,185752),(1011,190,188002),(916,174,190033)] (by decide +kernel)
  have ha5 : m.a ≤ 5 → 768294 ≤ x.a :=
    h.ca.lower 5 768294 [(1978,431,217933),(1515,336,221829),(1250,281,224856),(1126,256,227416),(980,225,229664),(898,208,231704)] (by decide +kernel)
  have ha6 : m.a ≤ 6 → 726618 ≤ x.a :=
    h.ca.lower 6 726618 [(1988,516,259593),(1617,426,263495),(1197,319,266559),(1078,290,269082),(988,268,271326),(944,258,273380)] (by decide +kernel)
  have ha7 : m.a ≤ 7 → 684958 ≤ x.a :=
    h.ca.lower 7 684958 [(1995,601,301289),(1547,472,305152),(1337,412,308205),(1133,352,310742),(1013,317,313001),(889,280,315040)] (by decide +kernel)
  have ha8 : m.a ≤ 8 → 643266 ≤ x.a :=
    h.ca.lower 8 643266 [(1986,681,342936),(1537,533,346825),(1255,439,349857),(1087,383,352411),(956,339,354676),(872,311,356732)] (by decide +kernel)
  have hb3 : m.b ≤ 3 → 861511 ≤ x.b :=
    h.cb.lower 3 861511 [(1999,269,134603),(1553,215,138487)] (by decide +kernel)
  have hb4 : m.b ≤ 4 → 819841 ≤ x.b :=
    h.cb.lower 4 819841 [(1986,350,176269),(1599,288,180157)] (by decide +kernel)
  have hb5 : m.b ≤ 5 → 778169 ≤ x.b :=
    h.cb.lower 5 778169 [(1978,431,217933),(1515,336,221829)] (by decide +kernel)
  have hb6 : m.b ≤ 6 → 736503 ≤ x.b :=
    h.cb.lower 6 736503 [(1988,516,259593),(1617,426,263495)] (by decide +kernel)
  have hb7 : m.b ≤ 7 → 694846 ≤ x.b :=
    h.cb.lower 7 694846 [(1995,601,301289),(1547,472,305152)] (by decide +kernel)
  have hb8 : m.b ≤ 8 → 653173 ≤ x.b :=
    h.cb.lower 8 653173 [(1986,681,342936),(1537,533,346825)] (by decide +kernel)
  have hc3 : m.c ≤ 3 → 865395 ≤ x.c :=
    h.cc.lower 3 865395 [(1999,269,134603)] (by decide +kernel)
  have hc4 : m.c ≤ 4 → 823729 ≤ x.c :=
    h.cc.lower 4 823729 [(1986,350,176269)] (by decide +kernel)
  have hc5 : m.c ≤ 5 → 782065 ≤ x.c :=
    h.cc.lower 5 782065 [(1978,431,217933)] (by decide +kernel)
  have hc6 : m.c ≤ 6 → 740405 ≤ x.c :=
    h.cc.lower 6 740405 [(1988,516,259593)] (by decide +kernel)
  have hc7 : m.c ≤ 7 → 698709 ≤ x.c :=
    h.cc.lower 7 698709 [(1995,601,301289)] (by decide +kernel)
  have hc8 : m.c ≤ 8 → 657062 ≤ x.c :=
    h.cc.lower 8 657062 [(1986,681,342936)] (by decide +kernel)
  have hc9 : m.c ≤ 9 → 615386 ≤ x.c :=
    h.cc.lower 9 615386 [(1958,753,384612)] (by decide +kernel)
  have hc10 : m.c ≤ 10 → 573724 ≤ x.c :=
    h.cc.lower 10 573724 [(1959,835,426274)] (by decide +kernel)
  have hd3 : m.d ≤ 3 → 858470 ≤ x.d :=
    h.cd.lower 3 858470 [(1999,269,134603),(1553,215,138487),(1237,175,141528)] (by decide +kernel)
  have hd4 : m.d ≤ 4 → 816809 ≤ x.d :=
    h.cd.lower 4 816809 [(1986,350,176269),(1599,288,180157),(1245,228,183189)] (by decide +kernel)
  have hd5 : m.d ≤ 5 → 775142 ≤ x.d :=
    h.cd.lower 5 775142 [(1978,431,217933),(1515,336,221829),(1250,281,224856)] (by decide +kernel)
  have hd6 : m.d ≤ 6 → 733439 ≤ x.d :=
    h.cd.lower 6 733439 [(1988,516,259593),(1617,426,263495),(1197,319,266559)] (by decide +kernel)
  have hd7 : m.d ≤ 7 → 691793 ≤ x.d :=
    h.cd.lower 7 691793 [(1995,601,301289),(1547,472,305152),(1337,412,308205)] (by decide +kernel)
  have hd8 : m.d ≤ 8 → 650141 ≤ x.d :=
    h.cd.lower 8 650141 [(1986,681,342936),(1537,533,346825),(1255,439,349857)] (by decide +kernel)
  have la : 5 ≤ m.a := by
    by_contra! hm
    exact (show 800899 < 809965 by decide).not_ge
      ((ha4 (by omega)).trans h.hx.1)
  have lb : 4 ≤ m.b := by
    by_contra! hm
    exact (show 820199 < 861511 by decide).not_ge
      ((hb3 (by omega)).trans h.hx.2.1)
  have lc : 4 ≤ m.c := by
    by_contra! hm
    exact (show 833899 < 865395 by decide).not_ge
      ((hc3 (by omega)).trans h.hx.2.2.1)
  have ld : 4 ≤ m.d := by
    by_contra! hm
    exact (show 844599 < 858470 by decide).not_ge
      ((hd3 (by omega)).trans h.hx.2.2.2)
  have e0 : 6 ≤ m.a ∨ 8 ≤ m.d := by
    by_contra! hh
    obtain ⟨u0,u3⟩ := hh
    exact h.exclude 16 ⟨768294,0,0,691793⟩ (by decide +kernel)
      ⟨ha5 (Nat.le_of_lt_succ u0),Nat.zero_le _,Nat.zero_le _,hd7 (Nat.le_of_lt_succ u3)⟩
  have e1 : 5 ≤ m.c ∨ 9 ≤ m.d := by
    by_contra! hh
    obtain ⟨u2,u3⟩ := hh
    exact h.exclude 22 ⟨0,0,823729,650141⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc4 (Nat.le_of_lt_succ u2),hd8 (Nat.le_of_lt_succ u3)⟩
  have e2 : 6 ≤ m.c ∨ 8 ≤ m.d := by
    by_contra! hh
    obtain ⟨u2,u3⟩ := hh
    exact h.exclude 27 ⟨0,0,782065,691793⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc5 (Nat.le_of_lt_succ u2),hd7 (Nat.le_of_lt_succ u3)⟩
  have e3 : 6 ≤ m.a ∨ 7 ≤ m.c := by
    by_contra! hh
    obtain ⟨u0,u2⟩ := hh
    exact h.exclude 2 ⟨768294,0,740405,0⟩ (by decide +kernel)
      ⟨ha5 (Nat.le_of_lt_succ u0),Nat.zero_le _,hc6 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e4 : 8 ≤ m.c ∨ 7 ≤ m.d := by
    by_contra! hh
    obtain ⟨u2,u3⟩ := hh
    exact (hc31.elim (fun u => u.not_ge (hc7 (Nat.le_of_lt_succ u2))) (fun u => u.not_ge (hd6 (Nat.le_of_lt_succ u3))))
  have e5 : 10 ≤ m.c ∨ 6 ≤ m.d := by
    by_contra! hh
    obtain ⟨u2,u3⟩ := hh
    exact h.exclude 48 ⟨0,0,615386,775142⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc9 (Nat.le_of_lt_succ u2),hd5 (Nat.le_of_lt_succ u3)⟩
  have e6 : 5 ≤ m.b ∨ 11 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 45 ⟨0,819841,573724,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb4 (Nat.le_of_lt_succ u1),hc10 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e7 : 6 ≤ m.b ∨ 9 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 669 ⟨0,778169,657062,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb5 (Nat.le_of_lt_succ u1),hc8 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e8 : 7 ≤ m.b ∨ 8 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 41 ⟨0,736503,698709,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb6 (Nat.le_of_lt_succ u1),hc7 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e9 : 8 ≤ m.b ∨ 7 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact (hc27.elim (fun u => u.not_ge (hb7 (Nat.le_of_lt_succ u1))) (fun u => u.not_ge (hc6 (Nat.le_of_lt_succ u2))))
  have e10 : 9 ≤ m.b ∨ 6 ≤ m.c := by
    by_contra! hh
    obtain ⟨u1,u2⟩ := hh
    exact h.exclude 47 ⟨0,653173,782065,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb8 (Nat.le_of_lt_succ u1),hc5 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e11 : 7 ≤ m.a ∨ 7 ≤ m.d := by
    by_contra! hh
    obtain ⟨u0,u3⟩ := hh
    exact h.exclude 58 ⟨726618,0,0,733439⟩ (by decide +kernel)
      ⟨ha6 (Nat.le_of_lt_succ u0),Nat.zero_le _,Nat.zero_le _,hd6 (Nat.le_of_lt_succ u3)⟩
  have e12 : 7 ≤ m.a ∨ 6 ≤ m.c := by
    by_contra! hh
    obtain ⟨u0,u2⟩ := hh
    exact h.exclude 25 ⟨726618,0,782065,0⟩ (by decide +kernel)
      ⟨ha6 (Nat.le_of_lt_succ u0),Nat.zero_le _,hc5 (Nat.le_of_lt_succ u2),Nat.zero_le _⟩
  have e13 : 8 ≤ m.a ∨ 7 ≤ m.b := by
    by_contra! hh
    obtain ⟨u0,u1⟩ := hh
    exact h.exclude 57 ⟨684958,736503,0,0⟩ (by decide +kernel)
      ⟨ha7 (Nat.le_of_lt_succ u0),hb6 (Nat.le_of_lt_succ u1),Nat.zero_le _,Nat.zero_le _⟩
  have e14 : 9 ≤ m.a ∨ 5 ≤ m.b ∨ 5 ≤ m.d := by
    by_contra! hh
    obtain ⟨u0,u1,u3⟩ := hh
    exact h.exclude 160 ⟨643266,819841,0,816809⟩ (by decide +kernel)
      ⟨ha8 (Nat.le_of_lt_succ u0),hb4 (Nat.le_of_lt_succ u1),Nat.zero_le _,hd4 (Nat.le_of_lt_succ u3)⟩
  clear * - h₁ _h₂ la lb lc ld e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  simp only [Orders,Quad.LE]
  rcases e5 with v0|v0
  · rcases e13 with v1|v1
    · rcases e6 with v2|v2
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v1,v2,v0,ld⟩)))))
      · rcases e14 with v3|v3|v3
        · exfalso
          clear * - h₁ v3 lb v2 ld
          omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v1,v3,le_trans (by decide : 10 ≤ 11) v2,ld⟩)))))
        · exfalso
          clear * - h₁ v1 lb v2 v3
          omega
    · exfalso
      clear * - h₁ la v1 v0 ld
      omega
  · rcases e8 with v1|v1
    · rcases e4 with v2|v2
      · rcases e11 with v3|v3
        · exfalso
          clear * - h₁ v3 v1 v2 v0
          omega
        · exfalso
          clear * - h₁ la v1 v2 v3
          omega
      · rcases e3 with v3|v3
        · rcases e9 with v4|v4
          · rcases e2 with v5|v5
            · exact Or.inr (Or.inr (Or.inl ⟨v3,v4,v5,v2⟩))
            · rcases e10 with v6|v6
              · rcases e12 with v7|v7
                · rcases e1 with v8|v8
                  · exfalso
                    clear * - h₁ v7 v6 v8 v5
                    omega
                  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v7,v6,lc,v8⟩)))
                · exact Or.inr (Or.inr (Or.inl ⟨v3,le_trans (by decide : 8 ≤ 9) v6,v7,le_trans (by decide : 7 ≤ 8) v5⟩))
              · exact Or.inr (Or.inr (Or.inl ⟨v3,v4,v6,le_trans (by decide : 7 ≤ 8) v5⟩))
          · exact Or.inr (Or.inl ⟨v3,v1,v4,v2⟩)
        · rcases e0 with v4|v4
          · exact Or.inr (Or.inl ⟨v4,v1,v3,v2⟩)
          · exact Or.inl ⟨la,v1,v3,v4⟩
    · rcases e13 with v2|v2
      · rcases e6 with v3|v3
        · rcases e7 with v4|v4
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨v2,v4,v1,v0⟩))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v2,v3,v4,v0⟩))))
        · exfalso
          clear * - h₁ v2 lb v3 v0
          omega
      · rcases e11 with v3|v3
        · exfalso
          clear * - h₁ v3 v2 v1 v0
          omega
        · exfalso
          clear * - h₁ la v2 v1 v3
          omega

end Erdos699.Peaks.Eight.Quint.Geo.High.Extended
