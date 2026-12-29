module

public import Erdos699.Eight025Mass
public import Erdos699.Eight025Height
public import Erdos699.EightPeakRanges

/-!
# Residual estimates at the higher row threshold

Apply both degree bounds to the same vector after removing the shared
prime powers. The four lower bounds also control all gcds at the four
occupied positions, including the primes above seven.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Residual
open Nine ShortSpan ShortSpan.Three CyclicEight

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000

def floor025 (w : Quad) : Quad :=
  if w = ⟨5,1,0,2⟩ then ⟨593500,616200,561400,622700⟩
  else if w = ⟨2,0,1,5⟩ then ⟨653600,633900,584400,558100⟩
  else ⟨635900,617600,553900,525000⟩

def totalFloor (w : Quad) : ℕ :=
  if w = ⟨5,1,0,2⟩ then 2764900 else if w = ⟨2,0,1,5⟩ then 2758500 else 2726000

theorem sharp_score {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    (floor025 (residues n 3)).LE (score n j) ∧
    totalFloor (residues n 3) ≤ (score n j).sum := by
  have hw := slot_pack hij hj hbad
  have ht := slot_lt n
  have hd := slot_dvd n
  have hs : (Quad.pack (slot n)).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad hs (hd 2) (hd 3) (hd 5) (hd 7)
  have hn := high_height hij hj hbad (by
    rcases hr with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    exact Or.inr (Or.inr (Or.inl h)))
  have hy := vector_le n j (slot n)
  have h87 := lower87 hij hj hbad ht hd hw (by rcases hr with r|r|r <;> rw [r] <;> decide +kernel)
  have h118 := lower118 hij hj hbad ht hd hw (by rcases hr with r|r|r <;> rw [r] <;> decide +kernel)
  rcases hr with r|r|r <;> rw [r] at h87 h118 ⊢
  · have h := PeakBoundary.range2015 hin hn hy h87 h118
    exact ⟨h.1,h.2.2.1⟩
  · have h := PeakBoundary.range5102 hin hn hy h87 h118
    exact ⟨h.1,h.2.2.1⟩
  · have h := PeakBoundary.range1025 hin hn hy h87 h118
    exact ⟨h.1,h.2.2.1⟩

theorem gcd8_sharp {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    n^totalFloor (residues n 3) < (56 * Nat.gcd (n.choose 8) (n.choose j))^1000000 :=
  (Nat.pow_le_pow_right (by omega : 0 < n) (sharp_score hij hj hbad hr).2).trans_lt
    (gcd8_score hij hj hbad hr)

theorem common_sharp {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    let w := residues n 3
    let L := floor025 w
    common n j w.a ^ 1000000 < n^(1000000-L.a) ∧
    common n j w.b ^ 1000000 < n^(1000000-L.b) ∧
    common n j w.c ^ 1000000 < n^(1000000-L.c) ∧
    common n j w.d ^ 1000000 < n^(1000000-L.d) := by
  have h := (sharp_score hij hj hbad hr).1
  have hl : Quad.LE ⟨1,1,1,1⟩ (floor025 (residues n 3)) ∧
      (floor025 (residues n 3)).LE ⟨1000000,1000000,1000000,1000000⟩ := by
    rcases hr with e|e|e <;> rw [e] <;> decide
  rw [← slot_pack hij hj hbad] at h hl ⊢
  have h8 : 8 ≤ n := by omega
  have step (p L : ℕ) (hp : p.Prime) (ha : 1 ≤ L) (hb : L ≤ 1000000)
      (hc : L ≤ effective n j (slot n p) p) :=
    strict_bound hp ((slot_lt n p).trans_le h8) (slot_dvd n p) ha hb hc
  exact ⟨step 2 _ (by decide) hl.1.1 hl.2.1 h.1,
    step 3 _ (by decide) hl.1.2.1 hl.2.2.1 h.2.1,
    step 5 _ (by decide) hl.1.2.2.1 hl.2.2.2.1 h.2.2.1,
    step 7 _ (by decide) hl.1.2.2.2 hl.2.2.2.2 h.2.2.2⟩

end Erdos699.Peaks.Eight.Residual
