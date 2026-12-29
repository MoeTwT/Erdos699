module

public import Erdos699.EightAligned87
public import Erdos699.EightPeakRange5102
public import Erdos699.Eight025Height
public import Erdos699.EightOrdThreeValid
public import Erdos699.EightResidualBounds
import all Erdos699.EightResidualBounds
import all Erdos699.NineWeight

/-!
# Lower bounds on the large factors assigned to the first four labels

A failure at 5102 would require both descending products to be supported
almost entirely on large primes from the original row.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord5102
open Aligned Finset Slots Nine FlatThree.P87

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 1000000000

private theorem scaled {n D B X Z : ℕ} {pos m : ℕ → ℕ}
    (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) (hx : X^1000000 ≤ n^Z)
    (hw : n^D ≤ 2^B * X * ∏ p ∈ indices 8, top n 8 p ^ m (pos p)) :
    let w := (Quad.pack pos).map m
    D*1000000 ≤ Z + w.dot (levels n) + w.sum + B/100 := by
  let f := fun p => m (pos p)
  let U := fun p => low 9 1000000 n p + 1
  have hn' : 1 < n := lt_of_lt_of_le (by decide) hn9
  have hu : (∏ p ∈ indices 9, top n 8 p ^ f p)^1000000 ≤
      n^(∑ p ∈ indices 9, f p * U p) := by
    rw [← prod_pow, ← prod_pow_eq_pow_sum]
    apply prod_le_prod
    intro p hp
    rw [← pow_mul, Nat.mul_comm (f p), pow_mul, Nat.mul_comm (f p), pow_mul]
    apply Nat.pow_le_pow_left
    have hcomp : top n 8 p ≤ top n 9 p :=
      Nat.pow_le_pow_right (mem_filter.mp hp).2.pos (Finset.sup_le fun s hs =>
        le_sup (f := fun t => (n-t).factorization p) (range_mono (by decide : 8 ≤ 9) hs))
    apply (Nat.pow_le_pow_left hcomp _).trans
    apply (Nat.le_pow_clog hn' _).trans
    apply Nat.pow_le_pow_right (Nat.zero_lt_of_lt hn')
    change levelAt 9 1000000 n p ≤ levelAt 9 1000000 n p - 1 + 1
    clear hn
    omega
  rw [show indices 8 = indices 9 by decide +kernel] at hw
  have he := Nine.exponent_le (d:=1000000) (D:=D) (B:=B) hn hn'
    (Z:=Z + ∑ p ∈ indices 9, f p * U p) (by
      rw [pow_mul]
      apply (Nat.pow_le_pow_left hw _).trans
      rw [mul_pow, mul_pow, mul_assoc, pow_add]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hx hu))
  clear hn
  rw [Quad.pack_dot] at he
  have heq : (Quad.pack f).dot (Quad.pack U) =
      ((Quad.pack pos).map m).dot (levels n) + ((Quad.pack pos).map m).sum := by
    simp only [Quad.pack, Quad.dot, Quad.map, Quad.sum, levels, U, f, Nat.mul_add, Nat.mul_one]
    omega
  rw [heq] at he
  dsimp only
  omega

theorem paired_large {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    n^170259000 < pairedPart n j axis ^ 1000000 := by
  obtain ⟨pos,ht,hd,hw⟩ := Residual.positions hij hj hbad hr
  have hs : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad hs (hd 2) (hd 3) (hd 5) (hd 7)
  have hcap := PeakBoundary.weight5102 hin (CyclicEight.order5102_large hij hj hbad hr)
    (y:=levels n) ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  obtain ⟨F,hF,hb,hv⟩ := aligned_witness hij hj hin.large
  have h := Aligned.weighted (M:=444) (E:=357) hij hj ht hd hbad
    (by decide +kernel) (by decide) hF hb hv
  have hu : 840^444 * (pairedPart n j axis * 2^1585) ≤ 2^5899 * pairedPart n j axis := by
    rw [Nat.mul_comm (pairedPart n j axis), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide +kernel)
  by_contra! hsmall
  have hl := scaled (pos:=pos) (m:=m) hin.large (by omega) hsmall
    (h.trans (Nat.mul_le_mul_right _ hu))
  rw [hw] at hl
  change 357000000 ≤ 170259000 + Quad.dot ⟨33,77,91,58⟩ (levels n) + 259 + 58 at hl
  clear * - hl hcap
  omega

theorem one_side {n j x : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hx : x = j ∨ x = n-j) :
    n^83259000 < axisPart n x axis ^ 1000000 := by
  have h := paired_large hij hj hbad hr
  have he : pairedPart n j axis = axisPart n x axis * axisPart n (n-x) axis := by
    rcases hx with rfl|rfl
    · rfl
    rw [pairedPart, Nat.sub_sub_self (by omega : j ≤ n), Nat.mul_comm]
  have hu : axisPart n (n-x) axis ≤ n^87 :=
    (axis_le (by omega) (by decide +kernel : ∑ s ∈ range 8, axis s = 87)).trans
      (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  rw [he,mul_pow] at h
  by_contra! hsmall
  apply h.not_ge
  apply (Nat.mul_le_mul hsmall (Nat.pow_le_pow_left hu 1000000)).trans_eq
  rw [← pow_mul, ← pow_add]

theorem column_large {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    n^957000 < j^1000000 := by
  have hl := one_side hij hj hbad hr (Or.inl (rfl : j = j))
  have hu : axisPart n j axis ≤ j^87 := axis_le hij.le (by decide +kernel)
  by_contra! h
  apply hl.not_ge
  apply (Nat.pow_le_pow_left hu 1000000).trans
  rw [← pow_mul, Nat.mul_comm 87, pow_mul]
  exact (Nat.pow_le_pow_left h 87).trans_eq (pow_mul n 957000 87).symm

end Erdos699.Peaks.Eight.Ord5102
