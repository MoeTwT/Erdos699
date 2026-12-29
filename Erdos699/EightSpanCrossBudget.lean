module

public import Erdos699.EightSpanCrossProfile

/-!
# An unbounded range of logarithmic separations

For any choice of the four minima, P and Q denote the exponents
on the chosen subset and its complement. The excess of P+Q over
2.34 pays for extra derivatives. The base comparisons only involve
h = 10, 11, 12. The argument below propagates them to every h ≥ 10.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Nine

set_option maxHeartbeats 2200000

private abbrev base (P Q V H a r : ℕ) : Prop :=
  2340000 ≤ P+Q ∧ P ≤ 1000000 + 100*(P+Q-2340000) ∧
  ∀ i : Fin 3, ∀ e : Fin 2, 1000000*(H+a-i.val)+161*H+(H+e.val)*1000000 ≤
     (H+r-i.val)*P+V+(H+e.val)*Q

private theorem propagate {P Q V H a r h d z i j : ℕ} (hb : base P Q V H a r)
    (hH : 10 ≤ H ∧ H ≤ 12) (hh : h = H+3*z) (hd : d = h+a+z+h/200)
    (hi : i < h/125+3) (hl : h ≤ j) (hu : j ≤ h+1) :
    1000000*(d-i)+161*h+j*1000000 ≤ (h+r-i)*P+V+j*Q := by
  obtain ⟨hs,hp,hbase⟩ := hb
  let E := P+Q-2340000
  let l := min i 2
  let k := i-l
  let e := j-h
  have h0 : 1000000*(H+a-l)+161*H+(H+e)*1000000 ≤ (H+r-l)*P+V+(H+e)*Q :=
    hbase ⟨l,by unfold l; omega⟩ ⟨e,by unfold e; omega⟩
  have h1 : 100*k ≤ 3*z := by unfold k l; omega
  have h2 : 1000000*(h/200) ≤ 18000*z := by omega
  have h3 : k*P ≤ k*1000000 + 3*z*E := by
    refine (Nat.mul_le_mul_left k hp).trans ?_
    rw [Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul_right E (by omega : k*100 ≤ 3*z))
  have h4 : 3*z*P + 3*z*Q = 7020000*z + 3*z*E := by
    have he : P+Q = 2340000+E := by unfold E; omega
    rw [← mul_add, he, mul_add]
    omega
  have h5 : (h+r-i)*P + k*P = (H+r-l)*P + 3*z*P := by
    rw [← add_mul, ← add_mul, show h+r-i+k = H+r-l+3*z by unfold k l; omega]
  have h6 : j*Q = (H+e)*Q + 3*z*Q := by
    rw [← add_mul, show j = H+e+3*z by unfold e; omega]
  have h7 : k+l = i := by unfold k l; omega
  have h8 : j = h+e := by unfold e; omega
  omega

private abbrev tests (P Q : List ℕ) (u v : Mark) (H a r : ℕ) : Prop :=
  ∀ b c d e : Bool,
    let s : Mark := ⟨b,c,d,e⟩
    base (readBound P s) (readBound Q s.flip)
      (readBound P (s.both u) + readBound P (s.both v)) H a r

private def duoFloor : List ℕ :=
  [0,700000,555000,1330000,610000,1475000,1180000,2030000,
   610000,1350000,1192000,1967000,1265000,2100000,1820000,2720000]

private def threeFloor : List ℕ :=
  [0,590000,599000,1257000,553000,1155000,1263000,1975000,
   522000,1276000,1209000,1923000,1225000,1992000,1887000,2726000]

private abbrev dominated (P Q : List ℕ) : Prop :=
  ∀ a b c d : Bool, readBound P ⟨a,b,c,d⟩ ≤ readBound Q ⟨a,b,c,d⟩

private theorem lower_profile {P Q : List ℕ} {x : Quad} (hx : Profile Q x)
    (h : dominated P Q) : Profile P x := fun s => (h s.a s.b s.c s.d).trans (hx s)

private theorem lower_duo {x X : Quad} (h : Duo x) (hx : Profile (crossTable x) X) :
    Profile duoFloor X := by
  rcases h with rfl|rfl <;> exact lower_profile hx (by decide +kernel)

private theorem lower_three {x X : Quad} (h : placement x) (hx : Profile (crossTable x) X) :
    Profile threeFloor X := by
  rcases h with rfl|rfl|rfl <;> exact lower_profile hx (by decide +kernel)

private def bd : Mark := ⟨false,true,false,true⟩
private def ac : Mark := ⟨true,false,true,false⟩
private def emptyLayer : Mark := ⟨false,false,false,false⟩

private abbrev suite (P Q : List ℕ) (u : Mark) : Prop :=
  u.a.toNat + u.b.toNat + u.c.toNat + u.d.toNat = 2 ∧
  tests P Q u emptyLayer 10 5 1 ∧ tests P Q u u 11 6 1 ∧ tests P Q u u 12 5 0

private theorem forward : suite duoFloor threeFloor bd := by decide +kernel
private theorem reverse : suite threeFloor duoFloor ac := by decide +kernel

def CrossPlan (h p q d : ℕ) (X Y : Quad) : Prop :=
  ∃ (P Q : List ℕ) (R : ℕ) (u v : Mark), Profile P X ∧ Profile Q Y ∧ h ≤ R ∧
    (orders R u v).sum = p+p+q+q ∧
    ∀ i, i < h/125+3 → ∀ j, h ≤ j → j ≤ h+1 → ∀ s : Mark,
      1000000*(d-i)+161*h+j*1000000 ≤ charge P (R-i) u v s + j*readBound Q s.flip

private theorem plan_of_suite {P Q : List ℕ} {u : Mark} {h p q d : ℕ} {X Y : Quad}
    (hx : Profile P X) (hy : Profile Q Y) (hw : Schedule h p q d) (hcheck : suite P Q u) :
    CrossPlan h p q d X Y := by
  obtain ⟨hs,ha,hb,hc⟩ := hcheck
  obtain ⟨z,hw⟩ := hw
  rcases hw with ⟨hh,hp,hq,hd⟩|⟨hh,hp,hq,hd⟩|⟨hh,hp,hq,hd⟩
  · refine ⟨P,Q,h+1,u,emptyLayer,hx,hy,by omega,?_,?_⟩
    · simp only [orders, Quad.sum, emptyLayer, Bool.toNat_false]
      omega
    · rintro i hi j hl hu ⟨a,b,c,d⟩
      simpa only [charge, add_assoc] using
        propagate (ha a b c d) (by decide) hh hd hi hl hu
  · refine ⟨P,Q,h+1,u,u,hx,hy,by omega,?_,?_⟩
    · simp only [orders, Quad.sum]
      omega
    · rintro i hi j hl hu ⟨a,b,c,d⟩
      simpa only [charge, add_assoc] using
        propagate (hb a b c d) (by decide) hh hd hi hl hu
  · refine ⟨P,Q,h+0,u,u,hx,hy,by omega,?_,?_⟩
    · simp only [orders, Quad.sum]
      omega
    · rintro i hi j hl hu ⟨a,b,c,d⟩
      simpa only [charge, add_assoc] using
        propagate (hc a b c d) (by decide) hh hd hi hl hu

theorem cross_plan {x y X Y : Quad} {h p q d : ℕ} (hc : Cross x y)
    (hx : Profile (crossTable x) X) (hy : Profile (crossTable y) Y)
    (hw : Schedule h p q d) : CrossPlan h p q d X Y := by
  rcases hc with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact plan_of_suite (lower_duo h₁ hx) (lower_three h₂ hy) hw forward
  · exact plan_of_suite (lower_three h₁ hx) (lower_duo h₂ hy) hw reverse

end Erdos699.Peaks.Eight.ShortSpan.Three
