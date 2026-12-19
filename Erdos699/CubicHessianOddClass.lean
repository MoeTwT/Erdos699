module

public import Erdos699.CubicHessianSupport

/-!
# Prime discriminants up to dyadic squares and sixth powers

The two alternatives in the final theorem cover respectively p times
a square (for p equal to one modulo four) and 4p times a square.
The square may also include arbitrary inert primes.
-/

@[expose] public section
namespace Erdos699I3.Hessian

/-- The square factor can include any number of inert primes, two,
and the designated prime, as well as a single factor of three. -/
def Supported (p D z : ℕ) : Prop :=
  (¬ 9 ∣ z) ∧ ∀ q : ℕ, q.Prime → 3 < q → q ∣ z → q=p ∨ Inert q D

theorem Supported.powers {p : ℕ} (hp : p.Prime) (hl : 3 < p) (D a b : ℕ) :
    Supported p D (2^a*p^b) := by
  constructor
  · intro h
    have h3 : 3 ∣ 2^a*p^b := dvd_trans (by decide : 3 ∣ 9) h
    rcases Nat.prime_three.dvd_mul.mp h3 with h2|hp'
    · have := Nat.prime_three.dvd_of_dvd_pow h2
      omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.prime_three.dvd_of_dvd_pow hp')
    omega
  · intro q hq h3 hqz
    rcases hq.dvd_mul.mp hqz with h2|hqp
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
      omega
    exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp))

theorem Supported.no_escape {p D z : ℕ} (hs : Supported p D z)
    (hd : p ∣ D) (hn : ¬ p^2 ∣ D) (h3 : ¬ 3 ∣ D) :
    ¬ ∃ q : ℕ, EscapePrime q D z := by
  rintro ⟨q,hq,hqz,⟨rfl,h3'⟩|⟨hl,hi,hqD⟩⟩
  · exact hs.1 (h3'.resolve_left h3)
  · have hqp := (hs.2 q hq hl hqz).resolve_right hi
    subst q
    exact hn (hqD hd)

def PrimeClasses (e : ℕ) : Prop :=
  ∀ p z w : ℕ, p.Prime → 3 < p → Odd w → ¬ 3 ∣ w →
    (Supported p p z → e=p*z^2*w^6 → p%4=1 →
      (p=229 ∨ 568 ≤ p) ∧ (p%8=1 → 961 ≤ p)) ∧
    (Supported p (4*p) z → e=4*p*z^2*w^6 → p=79 ∨ 142 ≤ p)

theorem prime_classes {e : ℕ}
    (h : ∀ k z w : ℕ, e=k*z^2*w^6 → Odd w → ¬ 3 ∣ w → (k%4=0 ∨ k%4=1) →
      ExcludedClass k → ∃ p : ℕ, EscapePrime p k z) : PrimeClasses e := by
  intro p z w hp hl hw h3w
  have h3 : ¬ 3 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  have hps : ¬ p^2 ∣ p := by
    intro hd
    have := Nat.le_of_dvd hp.pos hd
    nlinarith
  constructor
  · intro hs he h4
    have hn : ¬ ExcludedClass p := fun hexc =>
      hs.no_escape (dvd_refl _) hps h3 (h p z w he hw h3w (Or.inr h4) hexc)
    have h469 : p ≠ 469 := by
      intro he'
      have h7 : 7 ∣ p := by rw [he']; decide
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp).mp h7
      omega
    unfold ExcludedClass at hn
    constructor
    · by_contra! h'
      exact hn (Or.inl ⟨h'.2,h'.1,by omega,h469⟩)
    · intro h8
      by_contra! h'
      exact hn (Or.inr (Or.inl ⟨h8,h'⟩))
  · intro hs he
    have h34 : ¬ 3 ∣ 4*p := fun hd => h3 ((Nat.prime_three.dvd_mul.mp hd).resolve_left (by decide))
    have hp4 : ¬ p^2 ∣ 4*p := by
      intro hd
      rw [sq,mul_comm 4 p] at hd
      have h4 := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (n:=2) (show p ∣ 2^2 from h4))
      omega
    by_contra! h'
    exact hs.no_escape (dvd_mul_left _ _) hp4 h34
      (h (4*p) z w he hw h3w (by omega) (Or.inl (by omega)))

end Erdos699I3.Hessian

namespace Erdos699I3

theorem i3_hessian_odd_class {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ a d e X : ℕ, (d=1 ∨ d=3) ∧ n=n.gcd j*d*2^a ∧ 36 ≤ a ∧ 229 ≤ e ∧
      3*j*(n-j)=(n-1)*(n.gcd j)^2*X ∧
      4*(n.gcd j)^2*X^3=d^4*e*(n-2)^2+12*X^2 ∧ Hessian.PrimeClasses e := by
  obtain ⟨a,d,e,X,hd,hn,ha,he,h1,h2,h⟩ := i3_hessian_class_prime hj hjn hg
  exact ⟨a,d,e,X,hd,hn,ha,he,h1,h2,Hessian.prime_classes h⟩

end Erdos699I3
