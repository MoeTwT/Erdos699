module

public import Erdos699.ColumnBorder
public import Erdos699.SevenClosure
public import Erdos699.NineClosure
public import Erdos699.OmaBand

/-!
# Exterior prime factors for all five remaining indices

The seventh column controls indices three through six, and the ninth
controls eight. Only the short range for j uses the separate ratio theorem.
-/

@[expose] public section
namespace Erdos699.ColumnBorder

/-- One above the row and one below the original interval, with distinct
prime bases. The distance bound couples the choices of the two integers. -/
theorem exterior {n i j k : ℕ} (hi : 3 ≤ i)
    (hc : (i < 7 ∧ k = 7) ∨ (i = 8 ∧ k = 9)) (hij : i < j) (hj : j ≤ n/2)
    (bad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    ∃ a t p q : ℕ, 1 ≤ a ∧ i ≤ t ∧ a+t ≤ k ∧ p.Prime ∧ q.Prime ∧ k ≤ p ∧ k ≤ q ∧
      p ≠ q ∧ modulus k p ∣ n+a ∧ modulus k q ∣ n-t ∧ q ∣ n.choose j := by
  have hk : k < j := by
    by_contra! h
    exact bad (E699H1.twelve_mul n i j (by omega) hij hj (by omega))
  apply pair (by omega) (by omega) hk hj bad
  intro N hN
  rcases hc with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact Seven.column_seven hk hN
  · exact column_nine hk hN

/-- In column six, a boundary hit at seven requires divisibility by 49. -/
theorem six {n j : ℕ} (hij : 6 < j) (hj : j ≤ n/2)
    (bad : ¬∃ p : ℕ, p.Prime ∧ 6 ≤ p ∧ p ∣ Nat.gcd (n.choose 6) (n.choose j)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 7 ≤ p ∧ 7 ≤ q ∧ p ≠ q ∧
      p ∣ n+1 ∧ q ∣ n-6 ∧ q ∣ n.choose j ∧ (p = 7 → 49 ∣ n+1) ∧
      (q = 7 → 49 ∣ n-6) := by
  obtain ⟨a,t,p,q,ha,ht,hk,hp,hq,hl,hr,hne,hd,he,hj'⟩ :=
    exterior (k:=7) (by decide) (.inl ⟨by decide,rfl⟩) hij hj bad
  obtain rfl : a = 1 := by omega
  obtain rfl : t = 6 := by omega
  exact ⟨p,q,hp,hq,hl,hr,hne,(prime_dvd _ _).trans hd,(prime_dvd _ _).trans he,hj',
    by rintro rfl; simpa [modulus] using hd,by rintro rfl; simpa [modulus] using he⟩

/-- At eight the upper neighbour is new. The lower prime also divides
the second coefficient, with no additional restriction on j. -/
theorem eight {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (bad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 11 ≤ p ∧ 11 ≤ q ∧ p ≠ q ∧
      p ∣ n+1 ∧ q ∣ n-8 ∧ q ∣ n.choose j := by
  obtain ⟨a,t,p,q,ha,ht,hk,hp,hq,hl,hr,hne,hd,he,hj'⟩ :=
    exterior (k:=9) (by decide) (.inr ⟨rfl,rfl⟩) hij hj bad
  obtain rfl : a = 1 := by omega
  obtain rfl : t = 8 := by omega
  have large {r : ℕ} (h : r.Prime) (hr : 9 ≤ r) : 11 ≤ r := by
    by_contra! hh
    interval_cases r <;> revert h <;> decide
  exact ⟨p,q,hp,hq,large hp hl,large hq hr,hne,(prime_dvd _ _).trans hd,
    (prime_dvd _ _).trans he,hj'⟩

/-- A row test on n+1 alone, independent of the size of n. -/
theorem smooth_successor {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n+1 → p ≤ 7) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_contra h
  obtain ⟨p,_,hp,_,hl,_,_,hd,_⟩ := eight hij hj h
  have := hs p hp hd
  omega

end Erdos699.ColumnBorder
