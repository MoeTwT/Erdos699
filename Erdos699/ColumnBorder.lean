module

public import Erdos699.Eighth
public import Erdos699.OmaDigits

/-!
# Moving a proved column along consecutive rows

Put a window of length k around the i terms ending at n. A witness for the
larger column must hit one of the two outside pieces if the smaller column
fails. Moving the window by single steps puts two such hits at distance
at most k. At the boundary prime k the hit requires k squared.
-/

@[expose] public section
namespace Erdos699.ColumnBorder

/-- The prime at the exact threshold must occur to a second power. -/
def modulus (k p : ℕ) : ℕ := if k = p then p^2 else p

theorem above {k p : ℕ} (hp : p.Prime) (h : k ≤ p) : k < modulus k p := by
  unfold modulus
  split
  · have := hp.two_le
    nlinarith
  · omega

theorem prime_dvd (k p : ℕ) : p ∣ modulus k p := by
  unfold modulus
  split
  · exact dvd_pow_self p (by decide)
  · exact dvd_refl _

private theorem position {N k p : ℕ} (hk : 0 < k) (hn : k ≤ N)
    (hp : p.Prime) (hkp : k ≤ p) (hd : p ∣ N.choose k) :
    N % modulus k p < k := by
  have h := (multiplied_position hk hn hp hp.ne_zero hd).1
  by_cases he : k = p
  · subst k
    simp only [modulus,ite_true]
    rwa [show p*p = p^2 by ring, Nat.factorization_pow_self hp] at h
  · have hnd : ¬p ∣ k := fun d => he (le_antisymm hkp (Nat.le_of_dvd hk d))
    rw [Nat.factorization_mul hk.ne' hp.ne_zero, add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, hp.factorization_self, zero_add, pow_one] at h
    simpa [modulus,he] using h

/-- A hit outside the first u positions descends from row n+u to row n. -/
private theorem descend {n u j k p : ℕ} (hj : j ≤ n) (hp : p.Prime)
    (hu : u ≤ (n+u) % modulus k p) (hpos : (n+u) % modulus k p < k)
    (hkp : k ≤ p) (hd : p ∣ (n+u).choose j) : p ∣ n.choose j := by
  have hn : ¬p ∣ (n+u).choose u := by
    intro h
    by_cases hz : u = 0
    · simp [hz,hp.not_dvd_one] at h
    have hlt := position (by omega : 0 < u) (by omega : u ≤ n+u) hp (by omega) h
    rw [modulus, ite_eq_right (by omega : u ≠ p), ← Nat.mod_mod_of_dvd (n+u) (prime_dvd k p),
      Nat.mod_eq_of_lt (hpos.trans_le hkp)] at hlt
    omega
  have hmul : p ∣ (n+u).choose u * n.choose j := by
    have he := Nat.choose_mul (n:=n+u) (show u ≤ n+u-j by omega)
    rw [Nat.choose_symm (by omega : j ≤ n+u), Nat.add_sub_cancel,
      show n+u-j-u = n-j by omega, Nat.choose_symm hj] at he
    rw [← he]
    exact dvd_mul_of_dvd_left hd _
  exact (hp.dvd_mul.mp hmul).resolve_left hn

/-- The lower alternative retains the same second coefficient. -/
theorem split {n i j k u : ℕ} (hi : 0 < i) (hik : i < k) (hu : i+u ≤ k) (hk : k < j)
    (hj : j ≤ n) (bad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hit : ∃ p : ℕ, p.Prime ∧ k ≤ p ∧ p ∣ Nat.gcd ((n+u).choose k) ((n+u).choose j)) :
    (∃ a p : ℕ, 1 ≤ a ∧ a ≤ u ∧ p.Prime ∧ k ≤ p ∧ modulus k p ∣ n+a) ∨
    (∃ t p : ℕ, i ≤ t ∧ t+u < k ∧ p.Prime ∧ k ≤ p ∧ modulus k p ∣ n-t ∧
      p ∣ n.choose j) := by
  obtain ⟨p,hp,hkp,hd⟩ := hit
  obtain ⟨h₁,h₂⟩ := Nat.dvd_gcd_iff.mp hd
  let r := (n+u) % modulus k p
  have hr : r < k := position (by omega) (by omega) hp hkp h₁
  have hdv : modulus k p ∣ n+u-r := Nat.dvd_sub_mod _
  rcases lt_or_ge r u with h|h
  · left
    refine ⟨u-r,p,by omega,by omega,hp,hkp,?_⟩
    rwa [show n+(u-r) = n+u-r by omega]
  right
  have hjp := descend hj hp h hr hkp h₂
  have ht : modulus k p ∣ n-(r-u) := by rwa [show n-(r-u) = n+u-r by omega]
  refine ⟨r-u,p,?_,by omega,hp,hkp,ht,hjp⟩
  by_contra! hlt
  have he := (Nat.modEq_iff_dvd' (by omega : r-u ≤ n)).mpr ((prime_dvd k p).trans ht)
  have hres : n % p = r-u := Eq.trans he.symm (Nat.mod_eq_of_lt (by omega))
  have hip := E699B3.dvd_choose_of_digit (k:=i) (n:=n) (e:=1) hp (by omega) (by decide)
    (by rwa [pow_one,hres,Nat.mod_eq_of_lt (by omega : i < p)])
  exact bad ⟨p,hp,by omega,Nat.dvd_gcd hip hjp⟩

/-- The two exterior hits are simultaneous. Their distance is bounded by the
larger column index, even when the two exterior pieces each have many terms. -/
theorem pair {n i j k : ℕ} (hi : 0 < i) (hik : i < k) (hk : k < j)
    (hj : j ≤ n/2) (bad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (solved : ∀ N : ℕ, j ≤ N/2 →
      ∃ p : ℕ, p.Prime ∧ k ≤ p ∧ p ∣ Nat.gcd (N.choose k) (N.choose j)) :
    ∃ a t p q : ℕ, 1 ≤ a ∧ i ≤ t ∧ a+t ≤ k ∧ p.Prime ∧ q.Prime ∧ k ≤ p ∧ k ≤ q ∧
      p ≠ q ∧ modulus k p ∣ n+a ∧ modulus k q ∣ n-t ∧ q ∣ n.choose j := by
  classical
  let U := fun a => 1 ≤ a ∧ ∃ p, p.Prime ∧ k ≤ p ∧ modulus k p ∣ n+a
  have hinit : ∃ a, U a ∧ a ≤ k-i := by
    rcases split hi hik (by omega : i+(k-i) ≤ k) hk (by omega) bad
      (solved (n+(k-i)) (by omega)) with ⟨a,p,ha,hl,hp,hkp,hd⟩|⟨t,q,ht,hh,_⟩
    · exact ⟨a,⟨ha,p,hp,hkp,hd⟩,hl⟩
    · omega
  obtain ⟨a₀,h₀,h₀k⟩ := hinit
  have hu : ∃ a, U a := ⟨a₀,h₀⟩
  let a := Nat.find hu
  obtain ⟨ha,p,hp,hkp,hd⟩ : U a := Nat.find_spec hu
  have hak : a ≤ k-i := (Nat.find_min' hu h₀).trans h₀k
  rcases split hi hik (by omega : i+(a-1) ≤ k) hk (by omega) bad
    (solved (n+(a-1)) (by omega)) with ⟨b,r,hb,hba,hr,hkr,hrd⟩|⟨t,q,ht,hk',hq,hkq,hqd,hqj⟩
  · exact (Nat.find_min hu (show b < a by omega) ⟨hb,r,hr,hkr,hrd⟩).elim
  refine ⟨a,t,p,q,ha,ht,by omega,hp,hq,hkp,hkq,?_,hd,hqd,hqj⟩
  rintro rfl
  have hl := Nat.le_of_dvd (by omega : 0 < n+a-(n-t)) (Nat.dvd_sub hd hqd)
  have := above hp hkp
  omega

end Erdos699.ColumnBorder
