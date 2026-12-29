module

public import Erdos699.EightGridMarks
public import Erdos699.EightPairMass
import all Erdos699.EightPairMass

/-!
# Multiple covers of the marked grid by lines

A list allows repeated lines. Each incidence charges the full prime powers
at the point. The determinant is nonzero even when the line contains many
more marked points than the two defining it.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.LineCover
open Finset Slots PairMass

set_option Elab.async false
set_option maxHeartbeats 2000000

abbrev Line := (ℕ × ℕ) × (ℕ × ℕ)

/-- Two distinct endpoints in the triangular grid. -/
def valid (l : Line) : Prop :=
  l.1.1 < 8 ∧ l.1.2 ≤ l.1.1 ∧ l.2.1 < 8 ∧ l.2.2 ≤ l.2.1 ∧ l.1 ≠ l.2

instance (l : Line) : Decidable (valid l) := by unfold valid; infer_instance

/-- The determinant equation, with all negative terms moved to the right. -/
def hit (x y : ℕ) (l : Line) : Bool :=
  decide (x*l.1.2 + l.2.1*y + l.1.1*l.2.2 = x*l.2.2 + l.1.1*y + l.2.1*l.1.2)

def value (n j : ℕ) (l : Line) : ℕ :=
  Nat.dist (n*l.1.2 + l.2.1*j + l.1.1*l.2.2) (n*l.2.2 + l.1.1*j + l.2.1*l.1.2)

variable {n j : ℕ}

private theorem cross {t v : ℕ} (ht : t ≤ n) (hv : v ≤ j) :
    (n-t)*(j-v) + n*v + t*j = n*j + t*v := by
  have h1 : (n-t)*(j-v) + (n-t)*v = (n-t)*j := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hv]
  have h2 : (n-t)*v + t*v = n*v := by rw [← Nat.add_mul, Nat.sub_add_cancel ht]
  have h3 : (n-t)*j + t*j = n*j := by rw [← Nat.add_mul, Nat.sub_add_cancel ht]
  omega

theorem value_bounds (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {l : Line} (hl : valid l) : 0 < value n j l ∧ value n j l ≤ 16*n := by
  obtain ⟨⟨t,s⟩,⟨u,v⟩⟩ := l
  change t < 8 ∧ s ≤ t ∧ u < 8 ∧ v ≤ u ∧ (t,s) ≠ (u,v) at hl
  obtain ⟨ht,hs,hu,hv,hne⟩ := hl
  have h1 := cross (by omega : t ≤ n) (by omega : v ≤ j)
  have h2 := cross (by omega : u ≤ n) (by omega : s ≤ j)
  have hn : (n-t)*(j-v) ≠ (n-u)*(j-s) := by
    by_cases h : t = u
    · subst u
      intro he
      have hvs := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n-t) he
      exact hne (by rw [show v = s by omega])
    exact PairMass.separated hij hj hbad ht hs hu h
  have ha : (n-t)*(j-v) ≤ n*j := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hb : (n-u)*(j-s) ≤ n*j := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hc := PairMass.spread hij hj ht (by omega : v < 8)
  have hd := PairMass.spread hij hj hu (by omega : s < 8)
  change 0 < Nat.dist (n*s+u*j+t*v) (n*v+t*j+u*s) ∧
    Nat.dist (n*s+u*j+t*v) (n*v+t*j+u*s) ≤ 16*n
  unfold Nat.dist
  omega

private theorem hit_dvd (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {l : Line} {p : ℕ} (hp : p ∈ primes n) (h : hit (n%p) (j%p) l) :
    top n 8 p ∣ value n j l := by
  obtain ⟨ht,hs,hdn,hdj,_⟩ := point hij hj hbad hp
  have hn : n%p ≡ n [MOD top n 8 p] := (Nat.modEq_iff_dvd' (by omega)).mpr hdn
  have hy : j%p ≡ j [MOD top n 8 p] := (Nat.modEq_iff_dvd' (by omega)).mpr hdj
  have ha := ((hn.mul_right l.1.2).add (hy.mul_left l.2.1)).add (Nat.ModEq.refl (l.1.1*l.2.2))
  have hb := ((hn.mul_right l.2.2).add (hy.mul_left l.1.1)).add (Nat.ModEq.refl (l.2.1*l.1.2))
  unfold hit at h
  rw [of_decide_eq_true h] at ha
  have he := ha.symm.trans hb
  exact dvd_add he.symm.dvd' he.dvd'

private theorem line_bound (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {l : Line} (hl : valid l) :
    (∏ p ∈ primes n, if hit (n%p) (j%p) l then top n 8 p else 1) ≤ 16*n := by
  obtain ⟨hv,hu⟩ := value_bounds hij hj hbad hl
  rw [← prod_filter]
  refine (Nat.le_of_dvd hv ?_).trans hu
  suffices ∀ S : Finset ℕ, S ⊆ (primes n).filter (fun p => hit (n%p) (j%p) l) →
      (∏ p ∈ S, top n 8 p) ∣ value n j l from this _ (Subset.refl _)
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    intro hs
    have hp' := mem_filter.mp (hs (mem_insert_self p S))
    have hs' := (subset_insert p S).trans hs
    have hc : (top n 8 p).Coprime (∏ q ∈ S, top n 8 q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hq' := (mem_filter.mp (hs' hq)).1
      exact ((Nat.coprime_primes (PairMass.mem hp'.1).1 (PairMass.mem hq').1).mpr
        (by rintro rfl; contradiction)).pow _ _
    rw [prod_insert hp]
    exact hc.mul_dvd_of_dvd_of_dvd (hit_dvd hij hj hbad hp'.1 hp'.2) (ih hs')

theorem incidence_bound (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {L : List Line} (hl : ∀ l ∈ L, valid l) :
    (∏ p ∈ primes n, (top n 8 p)^(L.countP (hit (n%p) (j%p)))) ≤ (16*n)^L.length := by
  induction L with
  | nil => simp
  | cons l L ih =>
    have h1 := line_bound hij hj hbad (hl l (by simp))
    have h2 := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
    have he (p : ℕ) :
        (top n 8 p)^((l::L).countP (hit (n%p) (j%p))) =
          (top n 8 p)^(L.countP (hit (n%p) (j%p))) *
          (if hit (n%p) (j%p) l then top n 8 p else 1) := by
      rw [List.countP_cons, pow_add]
      split <;> simp
    simp_rw [he]
    rw [prod_mul_distrib, List.length_cons, pow_succ]
    exact Nat.mul_le_mul h2 h1

/-- No list of at most 5m lines covers every mark at least m times. -/
theorem impossible (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {m : ℕ} {L : List Line} (hm : 0 < m) (hlen : L.length ≤ 5*m)
    (hl : ∀ l ∈ L, valid l)
    (hc : ∀ t : ℕ, t < 8 → ∀ s ∈ marks n j t, m ≤ L.countP (hit t s)) : False := by
  have h := (incidence_bound hij hj hbad hl).trans
    (Nat.pow_le_pow_right (by omega : 0 < 16*n) hlen)
  rw [pow_mul] at h
  apply (Nat.pow_lt_pow_left (high hij hj hbad) hm.ne').not_ge
  refine le_trans ?_ h
  rw [← prod_pow]
  apply prod_le_prod
  intro p hp
  obtain ⟨ht,_,_,_,_⟩ := point hij hj hbad hp
  have hmk : j%p ∈ marks n j (n%p) := by
    obtain ⟨hpr,h8,_⟩ := PairMass.mem hp
    exact mem_image.mpr ⟨p,mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hpr,Nat.dvd_sub_mod n,by omega⟩,h8⟩,rfl⟩
  exact Nat.pow_le_pow_right (pow_pos (PairMass.mem hp).1.pos _) (hc _ ht _ hmk)

end Erdos699.Peaks.Eight.LineCover
