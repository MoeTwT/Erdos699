module

public import Erdos699.TenTail

/-!
# Keeping the positions of four peaks

A collision leaves at most three groups. With distinct positions,
each pair contributes a loss of at least the smaller height.
-/

@[expose] public section
namespace Erdos699.Peaks.Ten
open Slots

private def w (i a : ℕ) := (12-i)*a

private def share (i j a b : ℕ) := i = j → a+b ≤ 2402

private theorem collide {i k l a b c d : ℕ} (hk : k < 10) (hl : l < 10)
    (hc : c ≤ 2400) (hd : d ≤ 2400) (hcd : min c d ≤ 2350)
    (hab : a+b ≤ 2402) (hac : share i k a c) (had : share i l a d)
    (hbc : share i k b c) (hbd : share i l b d) (hkl : share k l c d) :
    w i a + w i b + w k c + w l d + 20 ≤ 33*2400 := by
  have crude (x y : ℕ) : w x y ≤ 12*y := Nat.mul_le_mul_right y (Nat.sub_le _ _)
  have h1 := crude i a
  have h2 := crude i b
  have h3 := crude k c
  have h4 := crude l d
  by_cases h : i = k
  · have := hac h
    have := hbc h
    omega
  by_cases h' : i = l
  · have := had h'
    have := hbd h'
    omega
  by_cases h'' : k = l
  · have := hkl h''
    omega
  have hw : 12-i+(12-k)+(12-l) ≤ 33 := by omega
  have hu : w i a + w i b ≤ (12-i)*2402 := by
    unfold w
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ hab
  have hv : w k c ≤ (12-k)*2400 := Nat.mul_le_mul_left _ hc
  have hz : w l d ≤ (12-l)*2400 := Nat.mul_le_mul_left _ hd
  rcases le_total c d with h | h
  · have : w k c ≤ (12-k)*2350 := Nat.mul_le_mul_left _ (by omega)
    omega
  · have : w l d ≤ (12-l)*2350 := Nat.mul_le_mul_left _ (by omega)
    omega

private def before (i j : ℕ) : ℕ := if i < j then 1 else 0

private theorem rank {i j k l : ℕ} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (a : ℕ) :
    before j i*a + before k i*a + before l i*a ≤ i*a := by
  rw [← add_mul, ← add_mul]
  apply Nat.mul_le_mul_right
  unfold before
  split_ifs <;> omega

private theorem pair {i j : ℕ} (hij : i ≠ j) (a b : ℕ) :
    min a b ≤ before j i*a + before i j*b := by
  unfold before
  split_ifs <;> simp_all
  omega

private theorem distinct {i j k l : ℕ} (hi : i < 10) (hj : j < 10) (hk : k < 10) (hl : l < 10)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    {a b c d : ℕ} (h : 12*(a+b+c+d)+20 ≤ 33*2400 + reward a b c d) :
    w i a + w j b + w k c + w l d + 20 ≤ 33*2400 := by
  have loss : reward a b c d ≤ i*a + j*b + k*c + l*d := by
    have h1 := rank (i := i) hjk hjl hkl a
    have h2 := rank (i := j) hik hil hkl b
    have h3 := rank (i := k) hij hil hjl c
    have h4 := rank (i := l) hij hik hjk d
    have h5 := pair hij a b
    have h6 := pair hik a c
    have h7 := pair hil a d
    have h8 := pair hjk b c
    have h9 := pair hjl b d
    have h10 := pair hkl c d
    unfold reward
    omega
  have hw (x y : ℕ) (hx : x < 10) : w x y + x*y = 12*y := by
    unfold w
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  have ha := hw i a hi
  have hb := hw j b hj
  have hc := hw k c hk
  have hd := hw l d hl
  omega

private theorem positions {i j k l a b c d : ℕ}
    (hi : i < 10) (hj : j < 10) (hk : k < 10) (hl : l < 10)
    (ha : a ≤ 2400) (hb : b ≤ 2400) (hc : c ≤ 2400) (hd : d ≤ 2400)
    (h : safe a b c d)
    (hab : share i j a b) (hac : share i k a c) (had : share i l a d)
    (hbc : share j k b c) (hbd : share j l b d) (hcd : share k l c d) :
    w i a + w j b + w k c + w l d + 20 ≤ 33*2400 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := h
  have rev {x y u v : ℕ} (h : share x y u v) : share y x v u := by
    intro he
    rw [add_comm]
    exact h he.symm
  by_cases hij : i = j
  · subst j; exact collide hk hl hc hd h6 (hab rfl) hac had hbc hbd hcd
  by_cases hik : i = k
  · subst k
    have := collide hj hl hb hd h5 (hac rfl) hab had (rev hbc) hcd hbd
    omega
  by_cases hil : i = l
  · subst l
    have := collide hj hk hb hc h4 (had rfl) hab hac (rev hbd) (rev hcd) hbc
    omega
  by_cases hjk : j = k
  · subst k
    have := collide hi hl ha hd h3 (hbc rfl) (rev hab) hbd (rev hac) hcd had
    omega
  by_cases hjl : j = l
  · subst l
    have := collide hi hk ha hc h2 (hbd rfl) (rev hab) hbc (rev had) (rev hcd) hac
    omega
  by_cases hkl : k = l
  · subst l
    have := collide hi hj ha hb h1 (hcd rfl) (rev hac) (rev hbc) (rev had) (rev hbd) hab
    omega
  exact distinct hi hj hk hl hij hik hil hjk hjl hkl h0

theorem weighted {n : ℕ} (hn : 10 ≤ n) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 10) (hd : ∀ p, top n 10 p ∣ n-pos p)
    (hs : safe (level n 10 2) (level n 10 3) (level n 10 5) (level n 10 7)) :
    (∑ p ∈ indices 10, (12-pos p)*level n 10 p) + 20 ≤ 33*2400 := by
  have he : indices 10 = {2,3,5,7} := by decide +kernel
  have pair' {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
      share (pos p) (pos q) (level n 10 p) (level n 10 q) := by
    intro hpq
    have hcop : (top n 10 p).Coprime (top n 10 q) :=
      ((Nat.coprime_primes hp hq).mpr hne).pow _ _
    have hu := hcop.mul_dvd_of_dvd_of_dvd (hd p) (by rw [hpq]; exact hd q)
    apply overlap (by omega) hp hq
    exact (Nat.le_of_dvd (by have := ht p; omega : 0 < n-pos p) hu).trans (Nat.sub_le _ _)
  have hmax := level_max (by decide : 1 ≤ 10) hn
  rw [he]
  simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3,5,7} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5,7} : Finset ℕ)),
    Finset.sum_insert (by decide : (5 : ℕ) ∉ ({7} : Finset ℕ)), Finset.sum_singleton, ← add_assoc]
  exact positions (ht _) (ht _) (ht _) (ht _) (hmax _) (hmax _) (hmax _) (hmax _) hs
    (pair' (by decide) (by decide) (by decide)) (pair' (by decide) (by decide) (by decide))
    (pair' (by decide) (by decide) (by decide)) (pair' (by decide) (by decide) (by decide))
    (pair' (by decide) (by decide) (by decide)) (pair' (by decide) (by decide) (by decide))

end Erdos699.Peaks.Ten
