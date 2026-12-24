module

public import Erdos699.CubicMarkedDescent
public import Erdos699.CubicMarkedDirections
public import Erdos699.CubicHessianSquare

/-!
# Root tests for infinite discriminant families

The test for E and a list of moduli is independent of the row, its
two-adic exponent, and the extra square and sixth powers. Distinct
moduli must pass at the same shortest direction.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Binary

/-- Besides every divisor of 27 times the retained marked factor, the
prime factors of the sixth power can supply test moduli. -/
def MarkedModulus (E w u a m : ℕ) : Prop :=
  (0 < m ∧ m ∣ 27*w*2^a) ∨ (m.Prime ∧ 3 < m ∧ m ∣ w*u ∧ Nonsplit m E)

theorem marked_directions (f : Binary) {e E w u a d X G C N q : ℕ} (hv : f.Valid)
    (hd : f.disc=e) (ht : f.d=-(2^a:ℤ)) (D : Cover.Data G N X C q)
    (hd' : d=1 ∨ d=3) (he : d^4*e=C) (hz : (d:ℤ)^2*f.C=3*X)
    (hE : E%4=0 ∨ E%4=1) (hw : 0 < w) (hu : Odd u) (hu3 : ¬ 3 ∣ u)
    (hi : Admissible E w) (hx : e=E*w^2*u^6) (ms : List ℕ)
    (hms : ∀ m ∈ ms, MarkedModulus E w u a m) :
    directionCheck E ms = true := by
  obtain ⟨g,v,_,hg,hgd,_,hgt,_,hr⟩ := f.marked_roots hv hd ht D hd' he hz hE hw hu hu3 hi hx
  have hE0 : 0 < E := by
    by_contra! h
    have := D.cpos
    rw [hx,show E=0 by omega] at he
    simp at he
    omega
  apply g.directionCheck_sound hg hE0 hgd
  intro m hm
  rcases hms m hm with ⟨h0,h⟩|⟨hp,hl,hpu,hns⟩
  · refine ⟨h0,?_⟩
    rw [hgt,ht,show 27*((v:ℤ)^3*w* -(2:ℤ)^a)=(-(v:ℤ)^3)*(27*w*2^a) by ring]
    exact dvd_mul_of_dvd_right (by exact_mod_cast h : (m:ℤ) ∣ 27*(w:ℤ)*2^a) _
  exact ⟨hp.pos,(hr m hp hl hpu hns).1.mul_left _⟩

/-- Family certificates can be used for any discriminant and any finite
list of odd primes. An empty list tests existence of the direction alone. -/
def markedCertificate (E : ℕ) (ps : List ℕ) : Bool :=
  decide (E%4=0 ∨ E%4=1) &&
  (ps.all fun p => decide (p.Prime ∧ 3 < p) && inertCheck p E) &&
  !(directionCheck E ps)

theorem exclude_marked_certificate (f : Binary) {e E w u a d X G C N q : ℕ} (hv : f.Valid)
    (hd : f.disc=e) (ht : f.d=-(2^a:ℤ)) (D : Cover.Data G N X C q)
    (hd' : d=1 ∨ d=3) (he : d^4*e=C) (hz : (d:ℤ)^2*f.C=3*X)
    (hw : 0 < w) (hu : Odd u) (hu3 : ¬ 3 ∣ u) (hi : Admissible E w)
    (ps : List ℕ) (hcert : markedCertificate E ps = true)
    (hp : ∀ p ∈ ps, p ∣ w*u) :
    e ≠ E*w^2*u^6 := by
  intro hx
  rw [markedCertificate,Bool.and_eq_true,Bool.and_eq_true] at hcert
  obtain ⟨⟨h4,hl⟩,hn⟩ := hcert
  have hms : ∀ p ∈ ps, MarkedModulus E w u a p := by
    intro p hm
    have hc := List.all_eq_true.mp hl p hm
    rw [Bool.and_eq_true] at hc
    obtain ⟨hpr,hgt⟩ := of_decide_eq_true hc.1
    exact Or.inr ⟨hpr,hgt,hp p hm,Or.inl (inertCheck_sound hpr hc.2)⟩
  have ht' := f.marked_directions hv hd ht D hd' he hz (of_decide_eq_true h4)
    hw hu hu3 hi hx ps hms
  simp [ht'] at hn

set_option maxHeartbeats 3000000 in
/-- Each prime by itself permits a norm candidate, while the pair
cannot occur together. -/
theorem joint_5589 :
    directionCheck 5589 [11] = true ∧ directionCheck 5589 [83] = true ∧
    markedCertificate 5589 [11,83] = true := by
  decide +kernel

/-- This disallows every 5589 w² u⁶ with 11 and 83 dividing w u, subject
to the square support condition. The sixth power can have other factors. -/
theorem exclude_joint_5589 (f : Binary) {e w u a d X G C N q : ℕ} (hv : f.Valid)
    (hd : f.disc=e) (ht : f.d=-(2^a:ℤ)) (D : Cover.Data G N X C q)
    (hd' : d=1 ∨ d=3) (he : d^4*e=C) (hz : (d:ℤ)^2*f.C=3*X)
    (hw : 0 < w) (hu : Odd u) (hu3 : ¬ 3 ∣ u) (hi : Admissible 5589 w)
    (h11 : 11 ∣ w*u) (h83 : 83 ∣ w*u) :
    e ≠ 5589*w^2*u^6 := by
  apply f.exclude_marked_certificate hv hd ht D hd' he hz hw hu hu3 hi _ joint_5589.2.2
  intro p hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl <;> assumption


set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
/-- For the prime discriminant 62501 the two prime tests have disjoint
nonempty sets of possible directions. -/
theorem joint_62501 :
    Nat.Prime 62501 ∧ directionCheck 62501 [5] = true ∧
    directionCheck 62501 [17] = true ∧ markedCertificate 62501 [5,17] = true := by
  refine ⟨by norm_num,?_⟩
  decide +kernel

/-- Test the two base discriminants resulting from the two parities
of a positive exponent of p. The test at E p needs no marked prime. -/
def primeFamilyCheck (E p : ℕ) : Bool :=
  decide (¬ p^2 ∣ E*p) && markedCertificate E [p] && markedCertificate (E*p) []

private theorem admissible_two_prime {E p : ℕ} (hp : p.Prime)
    (hl : 3 < p) (hi : Nonsplit p E) (k r : ℕ) : Admissible E (2^k*p^r) := by
  intro q hq hqw
  rcases hq.dvd_mul.mp hqw with h|h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
  have hqp := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
  subst q
  exact Or.inr ⟨hl,hi⟩

/-- The exponent of p is unrestricted apart from positivity. The
auxiliary sixth power may contain p and any other primes above three. -/
theorem exclude_prime_family (f : Binary) {e E k r p u a d X G C N q : ℕ} (hv : f.Valid)
    (hd : f.disc=e) (ht : f.d=-(2^a:ℤ)) (D : Cover.Data G N X C q)
    (hd' : d=1 ∨ d=3) (he : d^4*e=C) (hz : (d:ℤ)^2*f.C=3*X)
    (hu : Odd u) (hu3 : ¬ 3 ∣ u) (hr : 0 < r) (hcheck : primeFamilyCheck E p = true) :
    e ≠ E*4^k*p^r*u^6 := by
  rw [primeFamilyCheck,Bool.and_eq_true,Bool.and_eq_true] at hcheck
  obtain ⟨⟨hs,h1⟩,h2⟩ := hcheck
  have h1' := h1
  rw [markedCertificate,Bool.and_eq_true,Bool.and_eq_true] at h1'
  have htst := List.all_eq_true.mp h1'.1.2 p (by simp)
  rw [Bool.and_eq_true] at htst
  obtain ⟨hp,hl⟩ := of_decide_eq_true htst.1
  have hp0 := hp.pos
  have h4 : (4:ℕ)^k=(2^k)^2 := by
    rw [← pow_mul,mul_comm k 2,pow_mul]
    norm_num
  intro hx
  rw [h4] at hx
  rcases Nat.even_or_odd r with ⟨s,h⟩|⟨s,h⟩
  · have hs0 : 0 < s := by omega
    have hi := admissible_two_prime hp hl (Or.inl (inertCheck_sound hp htst.2) : Nonsplit p E) k s
    apply f.exclude_marked_certificate hv hd ht D hd' he hz (by positivity) hu hu3 hi [p] h1
    · intro l hm
      obtain rfl := List.mem_singleton.mp hm
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ hs0.ne') _) _
    · rw [hx,h,pow_add]
      ring
  have hi := admissible_two_prime hp hl
    (Or.inr ⟨dvd_mul_left _ _,of_decide_eq_true hs⟩ : Nonsplit p (E*p)) k s
  apply f.exclude_marked_certificate hv hd ht D hd' he hz (by positivity) hu hu3 hi [] h2
  · simp
  · rw [hx,h,pow_succ,two_mul,pow_add]
    ring

/-- Each pair (E,p) excludes all E·4^k·p^r·u⁶ with k ≥ 0, r ≥ 1
and u coprime to six. The unrestricted theorem also accepts other pairs. -/
def primeFamilies : List (ℕ × ℕ) :=
  [(229,5),(229,17),(316,5),(469,5),(568,23),(592,11),(621,5),
   (733,17),(837,29),(961,5),(1944,5)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem primeFamilies_verified : primeFamilies.all (fun t => primeFamilyCheck t.1 t.2) = true := by
  decide +kernel

theorem exclude_listed_families (f : Binary) {e E k r p u a d X G C N q : ℕ} (hv : f.Valid)
    (hd : f.disc=e) (ht : f.d=-(2^a:ℤ)) (D : Cover.Data G N X C q)
    (hd' : d=1 ∨ d=3) (he : d^4*e=C) (hz : (d:ℤ)^2*f.C=3*X)
    (hu : Odd u) (hu3 : ¬ 3 ∣ u) (hr : 0 < r) (hm : (E,p) ∈ primeFamilies) :
    e ≠ E*4^k*p^r*u^6 :=
  f.exclude_prime_family hv hd ht D hd' he hz hu hu3 hr
    (List.all_eq_true.mp primeFamilies_verified (E,p) hm)

end Erdos699I3.Hessian.Binary

namespace Erdos699I3
open Hessian.Binary

/-- The same normalized discriminant is tested for all decompositions and
all lists of admissible marked moduli, without any upper bound on n. -/
theorem i3_marked_directions {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ (m : Form.Model n j) (a d e C : ℕ),
      Cover.Data m.G m.N m.X C m.q ∧ (d=1 ∨ d=3) ∧ m.N=d*2^a ∧ 36 ≤ a ∧
      d^4*e=C ∧ 229 ≤ e ∧
      ∀ E w u : ℕ, e=E*w^2*u^6 → (E%4=0 ∨ E%4=1) → 0 < w → Odd u → ¬ 3 ∣ u →
        Admissible E w → ∀ ms : List ℕ, (∀ r ∈ ms, MarkedModulus E w u a r) →
          directionCheck E ms=true := by
  obtain ⟨m,C,_,D⟩ := Form.exists_data hj hjn hg
  obtain ⟨a,d,e,f,hd,hN,ha,he,hnd,hc,ho,hf,_,hl,_,hz⟩ :=
    Hessian.associate_with_C m hj hjn hg D
  have h8 : (8:ℤ) ∣ f.d := by
    rw [hf]
    exact dvd_neg.mpr (pow_dvd_pow 2 (show 3 ≤ a by omega))
  refine ⟨m,a,d,e,C,D,hd,hN,ha,he,hl,?_⟩
  intro E w u hx hE hw hu hu3 hi
  exact f.marked_directions ⟨ho,h8,hc⟩ hnd hf D hd he hz hE hw hu hu3 hi hx

end Erdos699I3
