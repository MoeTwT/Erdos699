module

public import Erdos699.CubicDyadicFamilies
public import Erdos699.CubicMoreFamilies
public import Erdos699.CubicOddDiscriminants
public import Erdos699.CubicU568Family
public import Erdos699.CubicDyadicClasses

/-!
# Lower bounds after arbitrary dyadic square descent

The conclusions apply to *every* admissible remaining discriminant, even
when the original discriminant is arbitrarily large. Only the predicates
proved invariant under this descent are invoked for the reduced form.
-/

@[expose] public section
namespace Erdos699I3.Hessian

def DyadicLower (e : ℕ) : Prop :=
  ∀ E k : ℕ, e=E*4^k → (E%4=0 ∨ E%4=1) →
    621 ≤ E ∧ (4 ∣ E → 892 ≤ E) ∧ (8 ∣ E → 1016 ≤ E) ∧ (E%8=1 → 1849 ≤ E) ∧ E ≠ 837

theorem Binary.all_dyadic (f : Binary) {a e : ℕ} (hv : f.Valid) (he : 0 < e)
    (hd : f.disc=e) (ha : 36 ≤ a) (ht : f.d=-(2^a:ℤ)) (h8 : f.C%8=1)
    (hq : ∃ y : ℤ, 64 ∣ f.C*(f.C^2+3*(e:ℤ))-y^2)
    (hp : ∃ y : ℤ, 4*f.C^3-27*(e:ℤ)*(2^a:ℤ)^2+12*(e:ℤ)*f.C=y^2) :
    DyadicLower e := by
  intro E k hk hm
  have hE : 0 < E := Nat.pos_of_mul_pos_right (hk ▸ he : 0 < E*4^k)
  obtain ⟨g,hg,hgd,hgt,-,hgc,-⟩ := f.descend_dyadic_tests hv hd ht hk hm h8 hq hp
  have hlow : 568 ≤ E := by
    by_contra! h
    rcases g.below_568 hg hE hm hgd h with rfl|rfl|rfl
    · exact f.exclude_229_family hv hd ha ht h8 hq hp hk
    · exact f.exclude_316_family hv hd ha ht h8 hq hp hk
    · exact f.exclude_469_family hv hd ha ht h8 hq hp hk
  have w := g.witness hE hgd hg.1 hg.2.1 hg.2.2
  have h961 : E ≠ 961 := fun h => f.exclude_961_family hv hd ha ht h8 hq hp (h ▸ hk)
  have h837 : E ≠ 837 := fun h => f.exclude_837_family hv hd ha ht h8 hq hp (h ▸ hk)
  refine ⟨?_,?_,?_,fun h => g.split_gap hg hgd hE h h961,h837⟩
  · by_contra! hu
    by_cases h4 : E%8=4
    · have := (w.four_range hlow h4).1
      omega
    have := g.next_list hg hgt hgd w hlow (by omega) (by omega) hgc
    have h : E=568 := by omega
    exact f.exclude_568_family hv hd ha ht h8 hq hp (h ▸ hk)
  · intro h4
    by_contra! hu
    by_cases h88 : 8 ∣ E
    · have := g.next_list hg hgt hgd w hlow (by omega) (by omega) hgc
      have h : E=568 := by omega
      exact f.exclude_568_family hv hd ha ht h8 hq hp (h ▸ hk)
    have h16 : E%16=4 := by have := (w.four_range hlow (by omega)).2; omega
    have hw : g.disc=((E/4:ℕ):ℤ)*(2:ℤ)^2 := by omega
    have wh := g.square_witness (w:=2) (by decide) (show 0 < E/4 by omega) hw (by omega)
      (g.coprime_two hg.1 hg.2.1) hg.1 hg.2.1 hg.2.2
    have := (wh.bounds (by omega)).1
    omega
  · intro h88
    by_contra! hu
    have := g.next_list hg hgt hgd w hlow hu (by omega) hgc
    have h : E=568 := by omega
    exact f.exclude_568_family hv hd ha ht h8 hq hp (h ▸ hk)

/-- The odd-part bounds retain the parity of the exponent of two. -/
theorem DyadicLower.odd_part {e v h : ℕ} (d : DyadicLower e)
    (hm : e%4=0 ∨ e%4=1) (ho : Odd v) (he : e=2^h*v) :
    127 ≤ v ∧ (Even h → 223 ≤ v ∧ (v%4=1 → 621 ≤ v) ∧ (v%8=1 → 1849 ≤ v)) := by
  have hv2 := Nat.odd_iff.mp ho
  rcases Nat.even_or_odd h with ⟨r,hr⟩|⟨r,hr⟩
  · by_cases hv1 : v%4=1
    · have hkr : e=v*4^r := by rw [he,hr,pow_add,show (4:ℕ)=2*2 by decide,mul_pow]; ring
      obtain ⟨hl,-,-,h8,-⟩ := d v r hkr (Or.inr hv1)
      exact ⟨by omega,fun _ => ⟨by omega,fun _ => hl,h8⟩⟩
    have hr0 : r ≠ 0 := by
      intro h0
      simp [h0] at hr
      simp [hr] at he
      omega
    obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    have hkr : e=4*v*4^s := by
      rw [he,show h=s+s+2 by omega,pow_add,pow_add,show (4:ℕ)=2*2 by decide,mul_pow]
      ring
    have := (d _ _ hkr (by omega)).2.1 (dvd_mul_right _ _)
    exact ⟨by omega,fun _ => by omega⟩
  · have hr0 : r ≠ 0 := by
      intro h0
      norm_num [h0] at hr
      norm_num [hr] at he
      omega
    obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    have hkr : e=8*v*4^s := by
      rw [he,show h=s+s+3 by omega,pow_add,pow_add,show (4:ℕ)=2*2 by decide,mul_pow]
      ring
    have := (d _ _ hkr (by omega)).2.2.1 (dvd_mul_right _ _)
    exact ⟨by omega,fun h' => by rw [Nat.even_iff] at h'; omega⟩

end Erdos699I3.Hessian
