module

public import Erdos699.EightAbsGap
public import Erdos699.EightCyclicClosure
public import Erdos699.EightFirst
import all Erdos699.EightSpacing
import Mathlib.Tactic

/-!
# No affine coincidence between two different exceptional rows

Take the line through two of the matched pairs of small residues.
If its determinant at (n,m) vanishes, then it contains every matched
pair, by reducing modulo the seventh power of the corresponding prime.
The first row realizes offset zero, and the second realizes both zero
and one. This forces m ≤ n.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Affine
open Slots Nine
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

def det (a b c d x y : ℤ) : ℤ := (x-a)*(d-c) - (y-c)*(b-a)

private theorem mod_det {p : ℕ} {a b c d x y s t : ℤ}
    (hx : (p : ℤ) ∣ x-s) (hy : (p : ℤ) ∣ y-t) :
    (p : ℤ) ∣ det a b c d x y - det a b c d s t := by
  rw [show det a b c d x y - det a b c d s t = (x-s)*(d-c)-(y-t)*(b-a) by
    unfold det; ring]
  exact dvd_sub (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _)

private theorem norm {M a b c d x y : ℕ}
    (ha : a ≤ 7) (hb : b ≤ 7) (hc : c ≤ 7) (hd : d ≤ 7)
    (ha' : a ≤ M) (hc' : c ≤ M) (hx : x ≤ M) (hy : y ≤ M) :
    (det a b c d x y).natAbs ≤ 14*M := by
  unfold det
  apply (Int.natAbs_sub_le _ _).trans
  rw [Int.natAbs_mul, Int.natAbs_mul]
  have h1 : ((x:ℤ)-a).natAbs ≤ M := by omega
  have h2 : ((y:ℤ)-c).natAbs ≤ M := by omega
  have h3 : ((d:ℤ)-c).natAbs ≤ 7 := by omega
  have h4 : ((b:ℤ)-a).natAbs ≤ 7 := by omega
  exact (Nat.add_le_add (Nat.mul_le_mul h1 h3) (Nat.mul_le_mul h2 h4)).trans (by omega)

private theorem anchors {n m a b c d s t u : ℕ}
    (hn : 8 < n) (hlt : n < m) (ht : t ≤ 7) (hab : a ≠ b)
    (h₀ : det a b c d n m = 0) (h₁ : det a b c d 0 t = 0)
    (h₂ : det a b c d s 0 = 0) (h₃ : det a b c d u 1 = 0) : False := by
  have hne : (b:ℤ)-a ≠ 0 := by omega
  have eqn {x y : ℤ} (h : det a b c d x y = 0) :
      ((n:ℤ)-x)*(d-c) = ((m:ℤ)-y)*(b-a) := by
    unfold det at h h₀
    linear_combination h₀ - h
  have cross {x y : ℤ} (h : det a b c d x y = 0) :
      (m-(t:ℤ))*(n-x) = (m-y)*n := by
    apply mul_right_cancel₀ hne
    linear_combination (n:ℤ) * (eqn h) - ((n:ℤ)-x) * (eqn h₁)
  have h' := cross h₂
  have ht0 : t = 0 := by
    by_contra ht0
    have e : (0:ℤ) < (t:ℤ)*n := mul_pos (by omega) (by omega)
    have k : (0:ℤ) ≤ ((m:ℤ)-t)*s := mul_nonneg (by omega) (by omega)
    linarith only [h', e, k]
  have hu := cross h₃
  rw [ht0] at hu
  by_cases hz : u = 0
  · rw [hz] at hu
    push_cast at hu
    linarith
  · have hmu : (m:ℤ) ≤ (m:ℤ)*u := le_mul_of_one_le_right (by omega) (by omega)
    push_cast at hu
    linarith

private theorem stable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {p : ℕ} (hp : p ∈ indices 8) :
    ((p^7 : ℕ) : ℤ) ∣ (n:ℤ) - (n % p^3 : ℕ) := by
  have h : residues n 7 = residues n 3 := by
    rw [residues_eq_pack hij hj hbad (by decide) (by decide),
      residues_eq_pack hij hj hbad le_rfl (by decide)]
  have h' : n % p^7 = n % p^3 := by
    rcases four_cases hp with rfl|rfl|rfl|rfl
    · exact congrArg Quad.a h
    · exact congrArg Quad.b h
    · exact congrArg Quad.c h
    · exact congrArg Quad.d h
  rw [← h', ← Nat.cast_sub (Nat.mod_le _ _)]
  exact_mod_cast (show p^7 ∣ n - n % p^7 from Nat.dvd_sub_mod n)

private theorem occupied {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    (∃ p ∈ indices 8, n % p^3 = 0) ∧ (∃ p ∈ indices 8, n % p^3 = 1) := by
  let pos := fun p => n % top n 8 p
  have ht (p : ℕ) : pos p < 8 := by
    obtain ⟨s,hs,h⟩ := locate (by decide : 1 ≤ 8) n p
    have he : pos p = s % top n 8 p :=
      ((Nat.modEq_iff_dvd' (by omega : s ≤ n)).mpr h).symm
    exact he.trans_lt ((Nat.mod_le _ _).trans_lt hs)
  have hd (p : ℕ) : top n 8 p ∣ n - pos p := Nat.dvd_sub_mod n
  have h : residues n 3 = Quad.pack pos := residues_eq_pack hij hj hbad le_rfl (by decide)
  have hv (p : ℕ) (hp : p ∈ indices 8) : n % p^3 = pos p := by
    rcases four_cases hp with rfl|rfl|rfl|rfl
    · exact congrArg Quad.a h
    · exact congrArg Quad.b h
    · exact congrArg Quad.c h
    · exact congrArg Quad.d h
  obtain ⟨p,hp,he⟩ := zero_occupied hij hj hbad ht hd
  obtain ⟨q,hq,hf⟩ := one_occupied hij hj hbad ht hd
  exact ⟨⟨p,hp,(hv p hp).trans he⟩,⟨q,hq,(hv q hq).trans hf⟩⟩

private theorem lift {n m j k a b c d : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hlt : n < m) (ha : a ≤ 7) (hb : b ≤ 7) (hc : c ≤ 7) (hd : d ≤ 7)
    (hab : a ≠ b) (he : det a b c d n m = 0) : False := by
  have aux (p : ℕ) (hp : p ∈ indices 8) : det a b c d (n % p^3 : ℕ) (m % p^3 : ℕ) = 0 := by
    have hv := mod_det (a:=(a:ℤ)) (b:=b) (c:=c) (d:=d)
      (stable hij hj hbad hp) (stable hik hk hbad' hp)
    rw [he, zero_sub, dvd_neg] at hv
    have hu := Int.natAbs_dvd_natAbs.mpr hv
    rw [Int.natAbs_natCast] at hu
    have h₁ := (abs_position hij hj hbad hp).1
    have h₂ := (abs_position hik hk hbad' hp).1
    have h₃ := norm ha hb hc hd ha hc (Nat.le_of_lt_succ h₁) (Nat.le_of_lt_succ h₂)
    have h₄ := Nat.pow_le_pow_left (Finset.mem_filter.mp hp).2.two_le 7
    by_contra h
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr h) hu
    omega
  obtain ⟨p,hp,hp0⟩ := (occupied hij hj hbad).1
  obtain ⟨⟨q,hq,hq0⟩,⟨r,hr,hr1⟩⟩ := occupied hik hk hbad'
  have h1 := aux p hp
  have h2 := aux q hq
  have h3 := aux r hr
  rw [hp0, Nat.cast_zero] at h1
  rw [hq0, Nat.cast_zero] at h2
  rw [hr1, Nat.cast_one] at h3
  exact anchors (by omega) hlt (Nat.le_of_lt_succ (abs_position hik hk hbad' hp).1) hab he h1 h2 h3

end Erdos699.Peaks.Eight.Affine
