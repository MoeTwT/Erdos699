module

public import Erdos699.Pade

/-!
# An integer separation bound from the symmetric Padé identity

Taking k of the right parity makes the error and the main term reinforce
each other. No determinant nonvanishing assumption is needed.
-/

@[expose] public section

namespace Erdos699.Pade

private theorem signed_bound {A B P Q X Y k : ℕ}
    (ha : A = B+1) (hb : 0 < B) (hpa : P ∣ A) (hqb : Q ∣ B)
    (hpx : P^(2*k+1) ∣ X) (hqy : Q^(2*k+1) ∣ Y) (hy : 0 < Y)
    (hsgn : 0 ≤ (-1 : ℤ)^k * ((Y : ℤ) - X) ∧ (-1 : ℤ)^k * ((Y : ℤ) - X) ≤ 33) :
    (P*Q)^(2*k+1) ≤ (Y + 33 * B^(2*k+1)) * (2 * (7*A)^k) := by
  let N := 2*k+1
  let F := form k B (-1)
  let G := form k A 1
  let E := form k B A
  let σ := (-1 : ℤ)^k
  let Δ := σ * ((Y : ℤ) - X)
  have hΔ : 0 ≤ Δ ∧ Δ ≤ 33 := hsgn
  have hn : 0 < (B : ℤ) := by exact_mod_cast hb
  have he : (A : ℤ) = (B : ℤ) + 1 := by exact_mod_cast ha
  have ha' : 0 < (A : ℤ) := by omega
  have hg : 0 < G := form_pos k ha' one_pos
  have hE : 0 < E := form_pos k hn ha'
  have hGmax : G ≤ 2 * (7*(A : ℤ))^k := form_bound k ha' one_pos le_rfl (by omega)
  have hEmax : E ≤ 2 * (7*(A : ℤ))^k := form_bound k hn ha' (by omega) le_rfl
  have hi : (A : ℤ)^N * F - (B : ℤ)^N * G = σ * E := by
    simpa only [one_pow, mul_one] using identity k he
  let W := E * (Y : ℤ) + (B : ℤ)^N * G * Δ
  have hw : W = σ * ((A : ℤ)^N * F * Y - (B : ℤ)^N * G * X) := by
    have hσ : σ^2 = 1 := by
      unfold σ
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    unfold W Δ
    calc
      _ = σ * (σ * E) * Y + (B : ℤ)^N * G * (σ * (Y - (X : ℤ))) := by
        rw [← mul_assoc σ, ← pow_two, hσ, one_mul]
      _ = _ := by rw [← hi]; ring
  have hwp : 0 < W := by
    unfold W
    exact add_pos_of_pos_of_nonneg (by positivity) (by have := hΔ.1; positivity)
  have hd : ((P : ℤ) * Q)^N ∣ W := by
    rw [hw, mul_pow]
    apply dvd_mul_of_dvd_right
    apply dvd_sub
    · apply mul_dvd_mul
      · apply dvd_mul_of_dvd_left
        exact pow_dvd_pow_of_dvd (by exact_mod_cast hpa) _
      · exact_mod_cast hqy
    · rw [mul_comm ((P : ℤ)^N)]
      apply mul_dvd_mul
      · apply dvd_mul_of_dvd_left
        exact pow_dvd_pow_of_dvd (by exact_mod_cast hqb) _
      · exact_mod_cast hpx
  have hbound : ((P : ℤ) * Q)^N ≤ ((Y : ℤ) + 33 * (B : ℤ)^N) * (2 * (7*(A : ℤ))^k) := by
    calc
      _ ≤ W := Int.le_of_dvd hwp hd
      _ ≤ (2 * (7*(A : ℤ))^k) * Y + (B : ℤ)^N * (2 * (7*(A : ℤ))^k) * 33 := by
        unfold W
        have := hΔ.1
        have := hΔ.2
        gcongr
      _ = _ := by ring
  exact_mod_cast hbound


/-- A sufficient wholly numerical criterion for two prime-power divisors to
be incompatible in a length-34 interval. -/
private theorem impossible {A B P Q H n X Y k : ℕ}
    (ha : A = B+1) (hb : 0 < B) (hpa : P ∣ A) (hqb : Q ∣ B)
    (hpx : P^(2*k+1) ∣ X) (hqy : Q^(2*k+1) ∣ Y) (hy : 0 < Y) (hyn : Y ≤ n)
    (hsgn : 0 ≤ (-1 : ℤ)^k * ((Y : ℤ) - X) ∧ (-1 : ℤ)^k * ((Y : ℤ) - X) ≤ 33)
    (hH : (7*A)*H ≤ (P*Q)^2) (hB : B^2 ≤ H) (hk : 2 ≤ k)
    (hcost : 66 * B * (B^2)^2 + 2*H^2 ≤ (P*Q)*H^2) (hhigh : n < H^k) : False := by
  have h := signed_bound ha hb hpa hqb hpx hqy hy hsgn
  have h₁ : 66 * B * (B^2)^k + 2*H^k ≤ (P*Q)*H^k := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, pow_add]
    calc
      _ ≤ (66 * B * (B^2)^2 + 2*H^2) * H^t := by
        rw [Nat.add_mul]
        simp only [Nat.mul_assoc]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB _)))) _
      _ ≤ _ := by rw [← Nat.mul_assoc (P*Q)]; exact Nat.mul_le_mul_right _ hcost
  have hv : (Y + 33 * B^(2*k+1)) * 2 < (P*Q)*H^k := by
    rw [pow_succ, pow_mul, Nat.mul_comm ((B^2)^k), ← Nat.mul_assoc 33,
      Nat.add_mul, Nat.mul_comm _ 2, Nat.mul_comm (33 * B * (B^2)^k) 2,
      ← Nat.mul_assoc 2 (33 * B), ← Nat.mul_assoc 2 33, show 2*33 = 66 by decide]
    omega
  have hpos : 0 < (7*A)^k := by have : 0 < A := by omega
                                positivity
  apply (not_lt_of_ge h)
  calc
    _ = ((Y + 33 * B^(2*k+1)) * 2) * (7*A)^k := by rw [Nat.mul_assoc]
    _ < (P*Q)*H^k * (7*A)^k := Nat.mul_lt_mul_of_pos_right hv hpos
    _ = (P*Q) * ((7*A)*H)^k := by rw [mul_pow]; ring
    _ ≤ (P*Q) * ((P*Q)^2)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH _)
    _ = _ := by rw [pow_succ' _ (2*k), pow_mul]

/-- Height parameter H controls the sizes of the two exponents uniformly.
A second value of k is reserved for choosing the sign of the error. -/
theorem not_both {A B P Q H n X Y : ℕ}
    (ha : A = B+1) (hb : 0 < B) (hpa : P ∣ A) (hqb : Q ∣ B)
    (hH : (7*A)*H ≤ (P*Q)^2) (hB : B^2 ≤ H)
    (hcost : 66 * B * (B^2)^2 + 2*H^2 ≤ (P*Q)*H^2)
    (hh : 1 < H) (hn : H ≤ n) (hy : 0 < Y) (hyn : Y ≤ n)
    (hxy : X ≤ Y + 33) (hyx : Y ≤ X + 33)
    (hpx : P^(2*Nat.log H n+5) ∣ X) (hqy : Q^(2*Nat.log H n+5) ∣ Y) : False := by
  let t := Nat.log H n
  have ht : 1 ≤ t := Nat.log_pos hh hn
  have hn' : n < H^(t+1) := Nat.lt_pow_succ_log_self hh n
  have he : (-1 : ℤ)^(t+1) = 1 ∨ (-1 : ℤ)^(t+1) = -1 := by
    have h : ((-1 : ℤ)^(t+1))^2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    exact sq_eq_one_iff.mp h
  have hs : ∃ k : ℕ, t+1 ≤ k ∧ k ≤ t+2 ∧ 0 ≤ (-1 : ℤ)^k * ((Y : ℤ) - X) ∧
      (-1 : ℤ)^k * ((Y : ℤ) - X) ≤ 33 := by
    rcases he with he | he <;> rcases Nat.le_total X Y with h | h
    · exact ⟨t+1, le_rfl, by omega, by rw [he, one_mul]; omega, by rw [he, one_mul]; omega⟩
    · refine ⟨t+2, by omega, le_rfl, ?_⟩
      rw [pow_succ _ (t+1), he]; simp only [one_mul, neg_one_mul]; omega
    · refine ⟨t+2, by omega, le_rfl, ?_⟩
      rw [pow_succ _ (t+1), he]; simp only [neg_mul_neg, one_mul]; omega
    · refine ⟨t+1, le_rfl, by omega, ?_⟩
      rw [he, neg_one_mul]; omega
  obtain ⟨k, hkl, hku, hk⟩ := hs
  have hdeg : 2*k+1 ≤ 2*Nat.log H n+5 := by unfold t at hku; omega
  exact impossible ha hb hpa hqb ((pow_dvd_pow P hdeg).trans hpx)
    ((pow_dvd_pow Q hdeg).trans hqy) hy hyn hk hH hB (by omega) hcost
    (hn'.trans_le (Nat.pow_le_pow_right (by omega) hkl))

end Erdos699.Pade
