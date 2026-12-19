module

public import Erdos699.RowPairs
public import Erdos699.Third
public import Erdos699.Middle

/-!
# Slopes in the eighth column

When no square of 2, 3, 5 or 7 divides n, the denominator divides 210.
The exceptional residue 10 uses two shifts, selected modulo 9.
-/

@[expose] public section
namespace Erdos699.Row.Eight
open Finset

def clean (x : ℕ) := ¬4 ∣ x ∧ ¬9 ∣ x ∧ ¬25 ∣ x ∧ ¬49 ∣ x

instance (x : ℕ) : Decidable (clean x) := by unfold clean; infer_instance

def covers (x B : ℕ) : Prop :=
  clean x ∧ (2 ∣ x → 2 ∣ B) ∧ (3 ∣ x → 3 ∣ B) ∧
    (5 ∣ x → 5 ∣ B) ∧ (7 ∣ x → 7 ∣ B)

theorem usable {x B : ℕ} (h : covers x B) : allowed x 8 B := by
  intro p k hp hd hs
  by_cases hk : k = 0
  · simp [hk]
  obtain ⟨⟨h2,h3,h5,h7⟩,hb2,hb3,hb5,hb7⟩ := h
  have hk' := Nat.le_self_pow hk p
  have hp' := hp.two_le
  have hp4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  have hp6 : p ≠ 6 := by rintro rfl; exact (by decide : ¬Nat.Prime 6) hp
  have hp8 : p ≠ 8 := by rintro rfl; exact (by decide : ¬Nat.Prime 8) hp
  have hp0 : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by omega
  have hpx : p ∣ x := (dvd_pow_self p hk).trans hd
  have hk1 : k = 1 := by
    by_contra! hne
    have hdiv : p^2 ∣ x := (pow_dvd_pow _ (by omega : 2 ≤ k)).trans hd
    rcases hp0 with rfl | rfl | rfl | rfl
    · exact h2 hdiv
    · exact h3 hdiv
    · exact h5 hdiv
    · exact h7 hdiv
  rw [hk1,pow_one]
  rcases hp0 with rfl | rfl | rfl | rfl
  · exact hb2 hpx
  · exact hb3 hpx
  · exact hb5 hpx
  · exact hb7 hpx

def denom (s : ℕ) := s.gcd 210

theorem denom_pos (s : ℕ) : 0 < denom s := Nat.gcd_pos_of_pos_right s (by decide)

theorem slope {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (he : clean n) :
    ∃ a : ℕ, 0 < a ∧ a ≤ denom (n%210)/2 ∧ denom (n%210)*j = a*n ∧
      2*a ≠ denom (n%210) ∧ 3*a ≠ denom (n%210) := by
  let q := denom (n%210)
  have hq : 0 < q := denom_pos _
  have h0 : covers n q := by
    refine ⟨he,?_,?_,?_,?_⟩ <;> intro h <;> exact Nat.dvd_gcd (by omega) (by decide)
  have hd : n ∣ q*j := by
    simpa [q,Nat.dist_eq_max_sub_min] using
      support (a:=0) (q:=1) (t:=0) hij hj hbad (by decide) (usable h0) hq
  obtain ⟨a,ha⟩ := hd
  rw [Nat.mul_comm n a] at ha
  have ha0 := Nat.pos_of_mul_pos_right (ha ▸ Nat.mul_pos hq (by omega : 0 < j) : 0 < a*n)
  have eq {k : ℕ} (hk : k*a = q) : k*j = n := by
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [mul_left_comm,ha,← mul_assoc,hk]
  refine ⟨a,ha0,?_,ha,?_,?_⟩
  · have h : (2*a)*n ≤ q*n := by
      rw [mul_assoc, ← ha, mul_left_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    have := Nat.le_of_mul_le_mul_right h (by omega : 0 < n)
    change a ≤ q/2
    omega
  · intro h
    have := eq h
    exact hbad (near_middle (by decide) hij hj (by omega))
  · intro h
    have := eq h
    exact hbad (near_third (by decide) hij hj (by omega) (by omega))

def constant (B a q t : ℕ) := B * ∏ s ∈ range (t+1), Nat.dist (a*t) (q*s)

theorem fixed {n j t a q B : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hs : covers (n-t) B) (hB : 0 < B) (he : q*j = a*n) :
    n-t ∣ constant B a q t := by
  have h := support (q:=q) (a:=a) hij hj hbad ht (usable hs) hB
  have hw (s : ℕ) (hs : s ∈ range (t+1)) :
      Nat.dist (q*(j-s)) (a*(n-t)) = Nat.dist (a*t) (q*s) := by
    have hs' := mem_range.mp hs
    have hq := Nat.mul_le_mul_left q (show s ≤ j by omega)
    have ha := Nat.mul_le_mul_left a (show t ≤ n by omega)
    rw [Nat.mul_sub,Nat.mul_sub,Nat.dist_eq_max_sub_min,Nat.dist_eq_max_sub_min]
    omega
  unfold constant
  rw [prod_congr rfl hw] at h
  exact h

end Erdos699.Row.Eight
