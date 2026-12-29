module

public import Erdos699.EightLargeData
public import Erdos699.EightHighCaps19
public import Erdos699.EightHighCaps20
public import Erdos699.EightNeighbor35
public import Erdos699.EightNeighbor57Fourth

/-!
# Exact occupied orders in degrees nineteen and twenty

Start with the componentwise alternatives from the smaller height.
The improved contact inequalities remove the extra orders allowed by
the first intersection bound. Each degree uses one additional joint
price, at 5 and 7 in degree nineteen and at 3 and 5 in degree twenty.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Nine Slots Hk.Neighbors
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1000000000

private theorem exact_quad {m : Quad} {a b c d : ℕ}
    (h : m.a = a ∧ m.b = b ∧ m.c = c ∧ m.d = d) : m = ⟨a,b,c,d⟩ := by
  rcases m with ⟨w,x,y,z⟩
  simp only [Quad.mk.injEq]
  exact h

private theorem narrow19 {m : Quad} (hl : HighOrders 19 m)
    (hu : 33*m.a + 77*m.b + 91*m.c + 58*m.d ≤ 76*19)
    (hc : 4 ≤ m.c)
    (e0 : 5 < m.c ∨ 5 < m.d)
    (e1 : 4 < m.a ∨ 5 < m.c)
    (e2 : 6 < m.a ∨ 4 < m.b) :
    m = ⟨5,6,5,6⟩ ∨
      m = ⟨5,7,4,6⟩ ∨
      m = ⟨6,5,6,5⟩ ∨
      m = ⟨7,4,8,3⟩ := by
  simp only [HighOrders,Quad.LE] at hl
  rcases hl with hl|hl|hl|hl|hl|hl
  · exact Or.inl (exact_quad (by omega))
  · exact Or.inl (exact_quad (by omega))
  · exact Or.inr (Or.inl (exact_quad (by omega)))
  · exact Or.inr (Or.inr (Or.inr (exact_quad (by omega))))
  · exact Or.inr (Or.inr (Or.inl (exact_quad (by omega))))
  · omega

theorem classify19 {n j : ℕ} {m : Quad} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (h : LargeData 19 (levels n) m) :
    m = ⟨5,6,5,6⟩ ∨
      m = ⟨5,7,4,6⟩ ∨
      m = ⟨6,5,6,5⟩ ∨
      m = ⟨7,4,8,3⟩ := by
  have hn := PeakBoundary.triple_large hij hj hbad (Or.inr (Or.inl hr))
  choose pos ht hd using fun p => Slots.locate (by decide : 1 ≤ 8) n p
  have he : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad he (hd 2) (hd 3) (hd 5) (hd 7)
  have ha4 : m.a ≤ 4 → 769347 ≤ (levels n).a :=
    h.ca.lower 4 769347 [(1940,424,218593),(1343,298,221944),(1203,270,224498),(993,225,226657),(906,207,228555),(808,186,230285)] (by decide +kernel)
  have ha6 : m.a ≤ 6 → 663964 ≤ (levels n).a :=
    h.ca.lower 6 663964 [(1961,635,323851),(1400,458,327193),(1192,393,329757),(925,307,331968),(1048,350,334037),(781,262,335557)] (by decide +kernel)
  have hb4 : m.b ≤ 4 → 778054 ≤ (levels n).b :=
    h.cb.lower 4 778054 [(1940,424,218593),(1343,298,221944)] (by decide +kernel)
  have hc3 : m.c ≤ 3 → 834016 ≤ (levels n).c :=
    h.cc.lower 3 834016 [(1844,306,165982)] (by decide +kernel)
  have hc5 : m.c ≤ 5 → 728775 ≤ (levels n).c :=
    h.cc.lower 5 728775 [(1947,528,271223)] (by decide +kernel)
  have hd5 : m.d ≤ 5 → 722881 ≤ (levels n).d :=
    h.cd.lower 5 722881 [(1947,528,271223),(1428,392,274559),(1155,320,277117)] (by decide +kernel)
  have hc : 4 ≤ m.c := by
    by_contra! hlt
    exact (by decide : ¬834016 ≤ 833899) ((hc3 (Nat.le_of_lt_succ hlt)).trans h.base.hx.2.2.1)
  have e0 : 5 < m.c ∨ 5 < m.d := by
    by_contra! hg
    obtain ⟨hc,hd⟩ := hg
    have hx := fourth_corner57 (d:=722881) (c:=728775) hn hin (by decide +kernel)
    exact hx.elim (fun hl => hl.not_ge (hd5 hd)) (fun hl => hl.not_ge (hc5 hc))
  have e1 : 4 < m.a ∨ 5 < m.c := by
    by_contra! hg
    obtain ⟨ha,hc⟩ := hg
    exact h.base.exclude 36 ⟨769347,0,728775,0⟩ (by decide +kernel)
      ⟨ha4 ha,Nat.zero_le _,hc5 hc,Nat.zero_le _⟩
  have e2 : 6 < m.a ∨ 4 < m.b := by
    by_contra! hg
    obtain ⟨ha,hb⟩ := hg
    exact h.base.exclude 766 ⟨663964,778054,0,0⟩ (by decide +kernel)
      ⟨ha6 ha,hb4 hb,Nat.zero_le _,Nat.zero_le _⟩
  exact narrow19 h.base.degree19 h.base.cut₁ hc e0 e1 e2

private theorem narrow20 {m : Quad} (hl : HighOrders 20 m)
    (hu : 33*m.a + 77*m.b + 91*m.c + 58*m.d ≤ 76*20)
    (e0 : 7 < m.c ∨ 5 < m.d)
    (e1 : 4 < m.c ∨ 6 < m.d)
    (e2 : 6 < m.b ∨ 5 < m.c)
    (e3 : 5 < m.b ∨ 6 < m.c)
    (e4 : 5 < m.a ∨ 4 < m.c) :
    m = ⟨5,7,5,6⟩ ∨
      m = ⟨6,7,4,7⟩ ∨
      m = ⟨7,4,8,4⟩ := by
  simp only [HighOrders,Quad.LE] at hl
  rcases hl with hl|hl|hl|hl|hl
  · exact Or.inl (exact_quad (by omega))
  · omega
  · by_cases hc : 5 ≤ m.c
    · exact Or.inl (exact_quad (by omega))
    exact Or.inr (Or.inl (exact_quad (by omega)))
  · omega
  · exact Or.inr (Or.inr (exact_quad (by omega)))

theorem classify20 {n j : ℕ} {m : Quad} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (h : LargeData 20 (levels n) m) :
    m = ⟨5,7,5,6⟩ ∨
      m = ⟨6,7,4,7⟩ ∨
      m = ⟨7,4,8,4⟩ := by
  have hn := PeakBoundary.triple_large hij hj hbad (Or.inr (Or.inl hr))
  choose pos ht hd using fun p => Slots.locate (by decide : 1 ≤ 8) n p
  have he : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad he (hd 2) (hd 3) (hd 5) (hd 7)
  have ha5 : m.a ≤ 5 → 729790 ≤ (levels n).a :=
    h.ca.lower 5 729790 [(1980,511,258117),(1469,384,261450),(1235,326,264025),(1022,272,266214),(929,249,268106),(860,232,269849)] (by decide +kernel)
  have hb5 : m.b ≤ 5 → 738548 ≤ (levels n).b :=
    h.cb.lower 5 738548 [(1980,511,258117),(1469,384,261450)] (by decide +kernel)
  have hb6 : m.b ≤ 6 → 688541 ≤ (levels n).b :=
    h.cb.lower 6 688541 [(1993,614,308114),(1490,464,311457)] (by decide +kernel)
  have hc4 : m.c ≤ 4 → 791881 ≤ (levels n).c :=
    h.cc.lower 4 791881 [(1980,412,208117)] (by decide +kernel)
  have hc5 : m.c ≤ 5 → 741881 ≤ (levels n).c :=
    h.cc.lower 5 741881 [(1980,511,258117)] (by decide +kernel)
  have hc6 : m.c ≤ 6 → 691884 ≤ (levels n).c :=
    h.cc.lower 6 691884 [(1993,614,308114)] (by decide +kernel)
  have hc7 : m.c ≤ 7 → 641888 ≤ (levels n).c :=
    h.cc.lower 7 641888 [(1994,714,358110)] (by decide +kernel)
  have hd5 : m.d ≤ 5 → 735973 ≤ (levels n).d :=
    h.cd.lower 5 735973 [(1980,511,258117),(1469,384,261450),(1235,326,264025)] (by decide +kernel)
  have hd6 : m.d ≤ 6 → 685966 ≤ (levels n).d :=
    h.cd.lower 6 685966 [(1993,614,308114),(1490,464,311457),(1188,373,314032)] (by decide +kernel)
  have e0 : 7 < m.c ∨ 5 < m.d := by
    by_contra! hg
    obtain ⟨hc,hd⟩ := hg
    exact h.base.exclude 48 ⟨0,0,641888,735973⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc7 hc,hd5 hd⟩
  have e1 : 4 < m.c ∨ 6 < m.d := by
    by_contra! hg
    obtain ⟨hc,hd⟩ := hg
    exact h.base.exclude 690 ⟨0,0,791881,685966⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc4 hc,hd6 hd⟩
  have e2 : 6 < m.b ∨ 5 < m.c := by
    by_contra! hg
    obtain ⟨hb,hc⟩ := hg
    have hx := corner35 (b:=688541) (c:=741881) hn hin (by decide +kernel)
    exact hx.elim (fun hl => hl.not_ge (hb6 hb)) (fun hl => hl.not_ge (hc5 hc))
  have e3 : 5 < m.b ∨ 6 < m.c := by
    by_contra! hg
    obtain ⟨hb,hc⟩ := hg
    exact h.base.exclude 622 ⟨0,738548,691884,0⟩ (by decide +kernel)
      ⟨Nat.zero_le _,hb5 hb,hc6 hc,Nat.zero_le _⟩
  have e4 : 5 < m.a ∨ 4 < m.c := by
    by_contra! hg
    obtain ⟨ha,hc⟩ := hg
    exact h.base.exclude 38 ⟨729790,0,791881,0⟩ (by decide +kernel)
      ⟨ha5 ha,Nat.zero_le _,hc4 hc,Nat.zero_le _⟩
  exact narrow20 h.base.degree20 h.base.cut₁ e0 e1 e2 e3 e4

end Erdos699.Peaks.Eight.Quint.Geo.High
