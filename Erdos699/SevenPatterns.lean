module

public import Erdos699.SevenFour
public import Erdos699.SevenReverse
public import Erdos699.SevenInitial

/-!
# The four remaining residue triples in column seven

The maximal powers of 2, 3 and 5 exceed the cube root of the row.
Consequently the offsets are determined already by reduction modulo
8, 9 and 25. The six interpolation exclusions remove every ordering
of {0,1,3}. The three largest prime powers divide the first three
consecutive factors. Both orders with 3 at the middle factor are excluded.
-/

@[expose] public section
namespace Erdos699.Seven
open Peaks Peaks.Slots Finset

set_option exponentiation.threshold 1000000

def tags : Finset (ℕ × ℕ × ℕ) :=
  {(0,2,1), (1,0,2), (1,2,0), (2,0,1)}

theorem tags_card : tags.card = 4 := by decide +kernel

theorem tag_shape {a b c : ℕ} (h : (a,b,c) ∈ tags) :
    ({a,b,c} : Finset ℕ) = {0,1,2} := by
  have hs : ∀ t ∈ tags, ({t.1,t.2.1,t.2.2} : Finset ℕ) = {0,1,2} := by decide +kernel
  exact hs _ h

private theorem tag_of_distinct {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hs : a+b+c ≤ 4) (ho : (a,b,c) ≠ (3,1,0) ∧ (a,b,c) ≠ (3,0,1) ∧
      (a,b,c) ≠ (1,3,0) ∧ (a,b,c) ≠ (1,0,3) ∧ (a,b,c) ≠ (0,3,1) ∧ (a,b,c) ≠ (0,1,3))
    (hne : (a,b,c) ≠ (0,1,2)) (hnr : (a,b,c) ≠ (2,1,0)) :
    (a,b,c) ∈ tags := by
  have check : ∀ x y z : Fin 5, x.val ≠ y.val → x.val ≠ z.val → y.val ≠ z.val →
      x.val+y.val+z.val ≤ 4 →
      ((x.val,y.val,z.val) ≠ (3,1,0) ∧ (x.val,y.val,z.val) ≠ (3,0,1) ∧
       (x.val,y.val,z.val) ≠ (1,3,0) ∧ (x.val,y.val,z.val) ≠ (1,0,3) ∧
       (x.val,y.val,z.val) ≠ (0,3,1) ∧ (x.val,y.val,z.val) ≠ (0,1,3)) →
      (x.val,y.val,z.val) ≠ (0,1,2) → (x.val,y.val,z.val) ≠ (2,1,0) →
      (x.val,y.val,z.val) ∈ tags := by decide +kernel
  exact check ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ hab hac hbc hs ho hne hnr

theorem lock_offset {n j p d t B X : ℕ} (hn : 7 < n) (hp : p.Prime)
    (ht : t < 7) (hq : 7 ≤ p^d) (hs : (p^d)^B ≤ X)
    (h : X < (p^(Nat.gcd (n.choose 7) (n.choose j)).factorization p)^B)
    (hd : top n 7 p ∣ n-t) : n % p^d = t := by
  have hl : X < (top n 7 p)^B :=
    h.trans_le (Nat.pow_le_pow_left (part_le (j := j) hn hp) _)
  have he : d ≤ depth n 7 p := by
    by_contra! he
    have hu : top n 7 p ≤ p^d := Nat.pow_le_pow_right hp.pos he.le
    exact (not_le_of_gt hl) ((Nat.pow_le_pow_left hu _).trans hs)
  have hdv : p^d ∣ n-t := (pow_dvd_pow _ he).trans hd
  have hr := Nat.add_mod (n-t) t (p^d)
  rw [Nat.sub_add_cancel (by omega : t ≤ n), Nat.mod_eq_zero_of_dvd hdv, zero_add,
    Nat.mod_mod, Nat.mod_eq_of_lt (ht.trans_le hq)] at hr
  exact hr

theorem pattern {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j)) :
    (n % 8, n % 9, n % 25) ∈ tags ∧
    top n 7 2 ∣ n - n%8 ∧ top n 7 3 ∣ n - n%9 ∧ top n 7 5 ∣ n - n%25 := by
  have hn : 2^524288 ≤ n := le_of_not_gt (fun h => hbad (seven_initial hij hj h))
  have hn' : 7 < n := by omega
  choose pos ht hd using fun p => locate (by decide : 1 ≤ 7) n p
  obtain ⟨h23,h25,h35⟩ := distinct hn hij hj hbad ht hd
  have hsum := position_sum_four hn hij hj hbad ht hd
  obtain ⟨h2,h3,h5⟩ := factors hn hij hj hbad
  have e2 : n % 8 = pos 2 := lock_offset (j := j) (B := 3) (d := 3) hn' Nat.prime_two (ht 2)
    (by decide) (le_trans (by decide +kernel) hn) h2 (hd 2)
  have e3 : n % 9 = pos 3 := lock_offset (j := j) (B := 3) (d := 2) hn' Nat.prime_three (ht 3)
    (by decide) (le_trans (by decide +kernel) hn) h3 (hd 3)
  have e5 : n % 25 = pos 5 := lock_offset (j := j) (B := 3) (d := 2) hn' (by decide : Nat.Prime 5)
    (ht 5) (by decide) (le_trans (by decide +kernel) hn) h5 (hd 5)
  have ho := ordered_exclusions hn hij hj hbad ht hd
  have hne := exclude012 hn hij hj hbad ht hd e2 e3 e5
  have hnr := exclude210 hn hij hj hbad ht hd e2 e3 e5
  rw [e2,e3,e5]
  exact ⟨tag_of_distinct h23 h25 h35 hsum ho hne hnr,hd 2,hd 3,hd 5⟩

end Erdos699.Seven
