module

public import Erdos699.EightTripleForms
public import Erdos699.EightTripleBudget

/-!
# Short intervals for three placements

Each profile is indexed by subsets of the four primes. The index
is the sum of 1, 2, 4, 8 over the selected coordinates, in that order.
The entries use the millionth units of the exponent estimates.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Nine Abs Polynomial

set_option Elab.async false
set_option maxHeartbeats 6500000

def sums2015 : List ℕ :=
  [0,642000,612000,1320000,584000,1238000,1333000,2045000,
   550000,1283000,1210000,1930000,1279000,2030000,1976000,2754000]

def sums5102 : List ℕ :=
  [0,590000,599000,1257000,561000,1155000,1365000,1975000,
   596000,1276000,1232000,1923000,1367000,1999000,2067000,2744000]

def sums1025 : List ℕ :=
  [0,634000,617000,1358000,553000,1205000,1263000,2019000,
   522000,1298000,1209000,1992000,1225000,1992000,1887000,2726000]

def Blocked (x y : Quad) (P Q : List ℕ) (t : ℕ) : Prop :=
  ∃ (K : Quad) (a b d : ℕ), (a ≤ 25 ∧ b ≤ 25 ∧ d ≤ 25) ∧ FormData x y K a b d ∧
    ∀ X Y : Quad, Profile P X → Profile Q Y →
      cost a b d t ≤ min (1000*K.a*X.a) (t*Y.a) + min (1000*K.b*X.b) (t*Y.b) +
        min (1000*K.c*X.c) (t*Y.c) + min (1000*K.d*X.d) (t*Y.d)

theorem block {x y K : Quad} {P Q : List ℕ} {t a b d : ℕ}
    (L R r : ℕ) (u v : Mark) (h : FormData x y K a b d)
    (hK : orders r u v = K) (hc : a ≤ 25 ∧ b ≤ 25 ∧ d ≤ 25)
    (hv : checkAll P Q r u v a b d L R = true) (hl : L ≤ t) (hr : t ≤ R) :
    Blocked x y P Q t :=
  ⟨K,a,b,d,hc,h,fun _ _ hx hy => triple_budget hx hy hK hv hl hr⟩

end Erdos699.Peaks.Eight.ShortSpan.Three
