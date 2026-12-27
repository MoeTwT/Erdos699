module

public import Erdos699.EightAbsProfile
public import Erdos699.EightEarlySides1620Poly102
public import Erdos699.EightEarlySevenPoly75
public import Erdos699.EightEarlyGridBounds
public import Erdos699.EightOffsetWheel
public import Erdos699.EightAPBridge

/-!
# A lower bound in the two orders with the power of five at 6 or 7

The degree 102 certificate and two pair estimates are used at 6.
The degree 75 certificate is enough at 7, with the usual pair bounds.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.SquareWeights
open Slots Nine
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 1000000000

def high (x : Quad) : Prop :=
  68000000 ≤ 20*x.a + 50*x.b + 25*x.d ∨ 68000000 ≤ 50*x.a + 20*x.b + 25*x.d

private theorem six {x : Quad} (hp : pairedBounds x) (hm : x.LE ⟨999999,999999,999999,999999⟩)
    (h₁ : x.c ≤ 625112 ∨ x.d ≤ 755098) (h₂ : x.b ≤ 675112 ∨ x.c ≤ 780785)
    (hw : 259000000 ≤ 90*x.a + 129*x.b + 39*x.c + 99*x.d + 357 + 81) :
    high x := by
  simp only [pairedBounds, Quad.sum, Quad.LE] at hp hm
  unfold high
  omega

private theorem seven {x : Quad} (hp : pairedBounds x) (hm : x.LE ⟨999999,999999,999999,999999⟩)
    (hw : 223000000 ≤ 80*x.a + 102*x.b + 26*x.c + 93*x.d + 301 + 56) :
    high x := by
  simp only [pairedBounds, Quad.sum, Quad.LE] at hp hm
  unfold high
  omega

theorem strong {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩ ∨ residues n 3 = ⟨2,0,7,1⟩) :
    high (levels n) := by
  choose pos ht hd using fun p => locate (by decide : 1 ≤ 8) n p
  have he (p : ℕ) (hp : p ∈ indices 8) : n % p^3 = pos p :=
    stable_residue hij hj hbad hp (ht p) (hd p)
      (Nat.pow_le_pow_left (Finset.mem_filter.mp hp).2.two_le 3)
      (by
        have hu : p ≤ 2^3 := (Finset.mem_range.mp (Finset.mem_filter.mp hp).1).le
        refine (Nat.pow_le_pow_left hu 3).trans ?_
        rw [← pow_mul]
        rcases four_cases hp with rfl|rfl|rfl|rfl <;>
          exact Nat.pow_le_pow_right (by decide) (by decide))
  have hpos : Quad.pack pos = residues n 3 := by
    unfold Quad.pack residues
    rw [he 2 (by decide),he 3 (by decide),he 5 (by decide),he 7 (by decide)]
  have hp := paired_bounds hij hj hbad
  have hm := levels_max (show 9 ≤ n by omega)
  rcases hr with hr|hr
  · obtain ⟨F,hF,hb,hv⟩ := Sides1620.P102.witness hij hj (large hij hj hbad)
    have hl := numerical (M:=627) (E:=259) (C:=8112) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hpos,hr] at hl
    apply six hp hm _ _ hl
    · exact Grid.edge (p:=5) (q:=7) (u:=625112) (v:=755098) (large hij hj hbad)
        (by omega) (by decide) (by decide) (by decide +kernel)
    · exact Grid.edge (p:=3) (q:=5) (u:=675112) (v:=780785) (large hij hj hbad)
        (by omega) (by decide) (by decide) (by decide +kernel)
  · obtain ⟨F,hF,hb,hv⟩ := LastSeven.P75.witness hij hj
    have hl := numerical (M:=542) (E:=223) (C:=5669) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hpos,hr] at hl
    exact seven hp hm hl

theorem peaks {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩ ∨ residues n 3 = ⟨2,0,7,1⟩) :
    (3 ≤ depth n 9 2 ∧ top n 9 2 ∣ n-2) ∧
    (3 ≤ depth n 9 3 ∧ top n 9 3 ∣ n) ∧
    (3 ≤ depth n 9 7 ∧ top n 9 7 ∣ n-1) := by
  have step (p s : ℕ) (hp : p ∈ indices 8) (he : n % p^3 = s) :
      3 ≤ depth n 9 p ∧ top n 9 p ∣ n-s := by
    obtain ⟨ht,hd⟩ := stable_small hij hj hbad hp
    have h3 : p^3 ∣ n - n % p^3 := Nat.dvd_sub_mod n
    rw [he] at ht hd h3
    have hl := ((Finset.mem_filter.mp hp).2.pow_dvd_iff_le_factorization
      (by omega : n-s ≠ 0)).mp h3
    exact ⟨hl.trans (Finset.le_sup (f:=fun t => (n-t).factorization p)
      (Finset.mem_range.mpr (by omega : s < 9))), ninth_dvd hij hj hbad hp (by omega) hd⟩
  have h₂ : n % 2^3 = 2 := by rcases hr with h|h <;> exact congrArg Quad.a h
  have h₃ : n % 3^3 = 0 := by rcases hr with h|h <;> exact congrArg Quad.b h
  have h₇ : n % 7^3 = 1 := by rcases hr with h|h <;> exact congrArg Quad.d h
  exact ⟨step 2 2 (by decide) h₂,step 3 0 (by decide) h₃,step 7 1 (by decide) h₇⟩

end Erdos699.Peaks.Eight.SquareWeights
