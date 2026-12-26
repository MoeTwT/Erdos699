module

public import Erdos699.SevenJetDenseCore

/-!
# Moving base-two digits to wider positions
-/

@[expose] public section
namespace Erdos699.Seven.Jet.Dense

theorem digits_split (h : Nat) (f : Nat → Nat) (m n : Nat) :
    digits h f (m+n) = digits h f m +
      digits h (fun i => f (m+i)) n * 2^(h*m) := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    rw [← Nat.add_assoc, digits, ih, digits,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_add, Nat.pow_add,
      Nat.add_mul, Nat.add_assoc, Nat.mul_assoc, Nat.mul_comm (2^(h*n))]

private theorem digit_bound {h w n : Nat} {f : Nat → Nat}
    (hp : digits h f n < 2^(h*n)) (hf : f n < 2^w) :
    digits h f (n+1) < 2^(w+h*n) := by
  rw [digits, Nat.shiftLeft_eq, Nat.pow_add]
  apply Nat.lt_of_lt_of_le (Nat.add_lt_add_right hp (f n * 2^(h*n)))
  rw [Nat.add_comm, ← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hf

theorem digits_lt {h n : Nat} {f : Nat → Nat} (hf : ∀ i, f i < 2^h) :
    digits h f n < 2^(h*n) := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (h*n)]
    exact digit_bound ih (hf n)

theorem wide_digits_lt (h r : Nat) {f : Nat → Nat} (hf : ∀ i, f i < 2^h) :
    digits (h*(r+1)) f r < 2^(h*r*r) := by
  cases r with
  | zero => simp [digits]
  | succ n =>
    have hn : h ≤ h*(n+1+1) := Nat.le_mul_of_pos_right h (by omega)
    have hs : ∀ i, f i < 2^(h*(n+1+1)) := fun i =>
      Nat.lt_of_lt_of_le (hf i) (Nat.pow_le_pow_right (by decide) hn)
    have he : h*(n+1)*(n+1) = h+h*(n+1+1)*n := by
      rw [Nat.mul_succ (h*(n+1)), Nat.mul_succ h (n+1), Nat.add_mul]
      rw [Nat.mul_succ h n]
      omega
    rw [he]
    exact digit_bound (digits_lt hs) (hf n)

theorem spread_digits (h k n : Nat) (f : Nat → Nat) (hf : ∀ i, f i < 2^h) :
    spread h k n (digits h f n) = digits k f n := by
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    match n with
    | 0 => simp [digits, spread]
    | 1 => simp [digits, spread]
    | n+2 =>
      let m := (n+2)/2
      let q := n+2-m
      have hm : m < n+2 := by unfold m; omega
      have hq : q < n+2 := by unfold q m; omega
      have he : m+q = n+2 := by unfold q m; omega
      have hsplit (a : Nat) : digits a f (n+2) =
          digits a f m + digits a (fun i => f (m+i)) q * 2^(a*m) := by
        rw [← digits_split, he]
      have ht : digits h f m < 2^(h*m) := digits_lt hf
      rw [spread, hsplit h]
      change spread h k m ((_ + _ * _) &&& (2^(h*m)-1)) +
        (spread h k q ((_ + _ * _) >>> (h*m)) <<< (k*m)) = _
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht,
        Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt ht, Nat.zero_add, ih m hm f hf,
        ih q hq _ (fun i => hf (m+i)), Nat.shiftLeft_eq, hsplit k]

end Erdos699.Seven.Jet.Dense
