module

public import Erdos699.CubicScaled
public import Erdos699.CubicSieve

/-!
# Combining a row sieve and a complementary gap between cubes

A row n = 2^h u with u odd is checked directly only for the smaller
cofactors. At larger cofactors we rule out every possible value of F,
using W³ = 54 F (2^h)² + y² with y*u < 3W.
-/

@[expose] public section
namespace Erdos699I3.Sieve.Extended

def valid (h b f w : ℕ) : Bool :=
  let A := 54*f*(2^h)^2
  decide ((w-1)^3 ≤ A ∧ A < w^3 ∧ 9*w^2 ≤ b^2*(w^3-A))

def block (h b : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | f, w::ws => valid h b f w && block h b (f+1) ws

def ok (h b a r : ℕ) (ws : List ℕ) : Bool :=
  a + ws.length == r && block h b a ws

def Gap (h b a r : ℕ) : Prop :=
  ∀ F W y : ℕ, a ≤ F → F < r → 0 < y →
    W^3 = 54*F*(2^h)^2 + y^2 → y*b < 3*W → False

private theorem single {h b F W y w : ℕ} (hb : 3 ≤ b) (hy : 0 < y)
    (he : W^3 = 54*F*(2^h)^2 + y^2) (hl : y*b < 3*W)
    (hw : valid h b F w = true) : False := by
  simp only [valid,decide_eq_true_eq] at hw
  obtain ⟨h1,h2,h3⟩ := hw
  have hlt : y < W := by have := Nat.mul_le_mul_left y hb; omega
  have hwu : w ≤ W := by
    by_contra! h
    have := Nat.pow_le_pow_left (show W ≤ w-1 by omega) 3
    have := pow_pos hy 2
    omega
  have hwl : W ≤ w := by
    by_contra! h
    have hW : 0 < W := by omega
    have hm : w^3 + y^2 < W^3 := by
      have hw' := Nat.pow_le_pow_left (show w ≤ W-1 by omega) 3
      have hy' := Nat.pow_le_pow_left (show y ≤ W-1 by omega) 2
      zify [show 1 ≤ W by omega] at hw' hy' ⊢
      nlinarith only [hw',hy',sq_nonneg ((W:ℤ)-1),show (0:ℤ) < W by omega]
    omega
  obtain rfl := le_antisymm hwu hwl
  rw [show w^3-54*F*(2^h)^2 = y^2 by omega] at h3
  have ht := Nat.pow_lt_pow_left hl (by decide : 2 ≠ 0)
  nlinarith only [h3,ht]

theorem certify {h b a r : ℕ} (ws : List ℕ)
    (hc : 3 ≤ b ∧ ok h b a r ws = true) : Gap h b a r := by
  intro F W y ha hr hy he hl
  simp only [ok,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨hb,rfl,hc⟩ := hc
  induction ws generalizing a with
  | nil => simp at hr; omega
  | cons w ws ih =>
    simp only [List.length_cons] at hr
    simp only [block,Bool.and_eq_true] at hc
    rcases eq_or_ne a F with h|h
    · subst a
      exact single hb hy he hl hc.1
    · apply ih (a := a+1) <;> first | exact hc.2 | omega

theorem Gap.join {h b a r c : ℕ} (x : Gap h b a r) (y : Gap h b r c) :
    Gap h b a c := by
  intro F W z ha hc hz he hl
  rcases lt_or_ge F r with h|h
  · exact x F W z ha h hz he hl
  · exact y F W z h hc hz he hl

private theorem start {n j u h a : ℕ} (hn : n = 2^h*u) (ho : Odd u) (hj : 3 < j)
    (hjn : 2*j ≤ n) (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (ha : a%2 = 1 ∧ 2^h*(a-2) ≤ 10^15) : a ≤ u := by
  have hlarge := (i3_large_row hj hjn hg).2
  have := Nat.odd_iff.mp ho
  by_contra! hb
  have := Nat.mul_le_mul_left (2^h) (show u ≤ a-2 by omega)
  omega

theorem combined {h a b r : ℕ} (s : Strip h a b) (t : Gap h b 1 r)
    (hc : (a%2 = 1 ∧ 2^h*(a-2) ≤ 10^15) ∧ 27*2^h ≤ 128*r*b^3) :
    Clear h 0 := by
  intro n j u hn ho _ hj hjn hg
  have hau := start hn ho hj hjn hg hc.1
  rcases lt_or_ge u b with hu|hu
  · exact s n j u hn hau hu ho hj hjn hg
  obtain ⟨F,W,y,hf,-,hy,hb,he,hl⟩ := i3_scaled_mordell hj hjn hg hn ho
  have hr : F < r := by
    by_contra! h
    exact (not_lt_of_ge (hc.2.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 128 h)
      (Nat.pow_le_pow_left hu 3)))) hb
  exact t F W y hf hr hy he (lt_of_le_of_lt (Nat.mul_le_mul_left _ hu) hl)

theorem finite_end {h a b : ℕ} (s : Strip h a b)
    (hc : (a%2 = 1 ∧ 2^h*(a-2) ≤ 10^15) ∧ 10^20 < 2^h*b) :
    Clear h (10^20) := by
  intro n j u hn ho hr hj hjn hg
  have hau := start hn ho hj hjn hg hc.1
  have hub : u < b := Nat.lt_of_mul_lt_mul_left (a := 2^h) (by omega)
  exact s n j u hn hau hub ho hj hjn hg

end Erdos699I3.Sieve.Extended
