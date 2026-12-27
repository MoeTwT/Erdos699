module

public import Erdos699.EightTwoFour
public import Erdos699.EightConcentrated

/-!
# Spacing of possible exceptional rows in column eight

Reducing a row modulo four powers does not lose its peak positions.
Two exceptional rows yielding the same four residues differ by a
multiple of the product. Count row indices, not pairs of columns.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Nine

def residues (n k : ℕ) : Quad :=
  ⟨n % 2^k, n % 3^k, n % 5^k, n % 7^k⟩

private theorem residues_eq_pack {n j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hk : 3 ≤ k) (hk' : k ≤ 1500000) :
    residues n k = Quad.pack (fun p => n % top n 8 p) := by
  let pos := fun p => n % top n 8 p
  have ht (p : ℕ) : pos p < 8 := by
    obtain ⟨s,hs,h⟩ := locate (by decide : 1 ≤ 8) n p
    have he : pos p = s % top n 8 p :=
      ((Nat.modEq_iff_dvd' (by omega : s ≤ n)).mpr h).symm
    exact he.trans_lt ((Nat.mod_le _ _).trans_lt hs)
  have hd (p : ℕ) : top n 8 p ∣ n - pos p := Nat.dvd_sub_mod n
  have he (p : ℕ) (hp : p ∈ indices 8) : n % p^k = pos p := by
    have hpr := (Finset.mem_filter.mp hp).2
    have h8 : p ≤ 2^3 := (Finset.mem_range.mp (Finset.mem_filter.mp hp).1).le
    have hh : 4500000 ≤ 100*threshold p := by
      rcases four_cases hp with rfl|rfl|rfl|rfl <;> decide
    refine stable_residue hij hj hbad hp (ht p) (hd p) ?_ ?_
    · exact (Nat.pow_le_pow_left hpr.two_le 3).trans (Nat.pow_le_pow_right hpr.pos hk)
    · exact (Nat.pow_le_pow_left h8 k).trans ((pow_mul 2 3 k).symm.le.trans
        (Nat.pow_le_pow_right (by decide) (by omega)))
  change residues n k = Quad.pack pos
  unfold residues Quad.pack
  rw [he 2 (by decide), he 3 (by decide), he 5 (by decide), he 7 (by decide)]

theorem residues_mem {n j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hk : 3 ≤ k) (hk' : k ≤ 1500000) :
    residues n k ∈ concentrated := by
  let pos := fun p => n % top n 8 p
  have ht (p : ℕ) : pos p < 8 := by
    obtain ⟨s,hs,h⟩ := locate (by decide : 1 ≤ 8) n p
    have he : pos p = s % top n 8 p :=
      ((Nat.modEq_iff_dvd' (by omega : s ≤ n)).mpr h).symm
    exact he.trans_lt ((Nat.mod_le _ _).trans_lt hs)
  have hd (p : ℕ) : top n 8 p ∣ n - pos p := Nat.dvd_sub_mod n
  rw [residues_eq_pack hij hj hbad hk hk']
  exact concentrated_cover hij hj hbad ht hd

theorem congruent_of_residues {n m k : ℕ} (h : residues n k = residues m k) :
    n ≡ m [MOD 210^k] := by
  have step {p q : ℕ} (hpq : Nat.Coprime p q)
      (hp : n ≡ m [MOD p^k]) (hq : n ≡ m [MOD q^k]) : n ≡ m [MOD (p*q)^k] := by
    rw [mul_pow]
    exact (Nat.modEq_and_modEq_iff_modEq_mul (hpq.pow k k)).mp ⟨hp,hq⟩
  exact step (p:=6) (q:=35) (by decide)
    (step (p:=2) (q:=3) (by decide) (congrArg Quad.a h) (congrArg Quad.b h))
    (step (p:=5) (q:=7) (by decide) (congrArg Quad.c h) (congrArg Quad.d h))

/-- Some two of the four prime powers occur at the same offset. -/
abbrev hasCollision (w : Quad) : Prop :=
  w.a = w.b ∨ w.a = w.c ∨ w.a = w.d ∨ w.b = w.c ∨ w.b = w.d ∨ w.c = w.d

/-- A collision forces the pair 3 and 5 at offset 1, with no other collision. -/
theorem repeated_residues {n j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : hasCollision (residues n 3)) (hk : 3 ≤ k) (hk' : k ≤ 1500000) :
    residues n k = ⟨2,1,1,0⟩ := by
  have h : residues n 3 ∈ shared :=
    List.mem_filter.mpr ⟨residues_mem hij hj hbad le_rfl (by decide), decide_eq_true hr⟩
  rw [shared_eq, List.mem_singleton] at h
  rw [residues_eq_pack hij hj hbad hk hk']
  rw [residues_eq_pack hij hj hbad le_rfl (by decide)] at h
  exact h

theorem repeated_congruence {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : hasCollision (residues n 3)) :
    n ≡ 7745626 [MOD 210^3] := by
  apply congruent_of_residues
  rw [repeated_residues hij hj hbad hr le_rfl (by decide)]
  decide +kernel

theorem rows_in_block {s : Finset ℕ} {a k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 1500000)
    (hbox : ∀ n ∈ s, a ≤ n ∧ n < a + 210^k)
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ concentrated.length := by
  refine le_trans ?_ concentrated.toFinset_card_le
  refine Finset.card_le_card_of_injOn (fun n => residues n k) ?_ ?_
  · intro n hn
    obtain ⟨j,hij,hj,h⟩ := hbad n hn
    exact List.mem_toFinset.mpr (residues_mem hij hj h hk hk')
  · have unique (n m : ℕ) (hn : n ∈ s) (hm : m ∈ s)
        (h : residues n k = residues m k) : m ≤ n := by
      by_contra! hlt
      have hd := (Nat.modEq_iff_dvd' hlt.le).mp (congruent_of_residues h)
      have hbig := Nat.le_of_dvd (by omega : 0 < m-n) hd
      have := (hbox n hn).1
      have := (hbox m hm).2
      omega
    intro n hn m hm h
    exact le_antisymm (unique m n hm hn h.symm) (unique n m hn hm h)

end Erdos699.Peaks.Eight
