module

public import Erdos699.Eight025Ranges

/-!
# The complete peak at every offset has exponent at most 0.877

We use the two interpolation bounds on the full level vector. The
upper bounds here apply before removing any shared prime powers.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Finset Slots Nine ShortSpan ShortSpan.Three CyclicEight Residual

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 1600000

private theorem widen {x y : Quad} (h : x.LE y)
    (hy : y.LE ⟨876999,876999,876999,876999⟩) :
    x.LE ⟨876999,876999,876999,876999⟩ :=
  ⟨h.1.trans hy.1,h.2.1.trans hy.2.1,h.2.2.1.trans hy.2.2.1,h.2.2.2.trans hy.2.2.2⟩

theorem full_limits {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    (levels n).LE ⟨876999,876999,876999,876999⟩ := by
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
  have hy : (levels n).LE (levels n) := ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  have hv := vector_le n j (slot n)
  have h87 := (lower87 hij hj hbad ht hd hw (by
    rcases hr with r|r|r <;> rw [r] <;> decide +kernel)).trans (Quad.dot_mono _ hv)
  have h118 := (lower118 hij hj hbad ht hd hw (by
    rcases hr with r|r|r <;> rw [r] <;> decide +kernel)).trans (Quad.dot_mono _ hv)
  rcases hr with r|r|r <;> rw [r] at h87 h118
  · exact widen (PeakBoundary.range2015 hin hn hy h87 h118).2.1 (by decide)
  · exact widen (PeakBoundary.range5102 hin hn hy h87 h118).2.1 (by decide)
  exact widen (PeakBoundary.range1025 hin hn hy h87 h118).2.1 (by decide)

private theorem distinct {f : ℕ → ℕ} (hf : Three.placement (Quad.pack f))
    {p q : ℕ} (hp : p ∈ indices 8) (hq : q ∈ indices 8) (he : f p = f q) : p = q := by
  have h : f 2 ≠ f 3 ∧ f 2 ≠ f 5 ∧ f 2 ≠ f 7 ∧
      f 3 ≠ f 5 ∧ f 3 ≠ f 7 ∧ f 5 ≠ f 7 := by
    let w := Quad.pack f
    change w.a ≠ w.b ∧ w.a ≠ w.c ∧ w.a ≠ w.d ∧ w.b ≠ w.c ∧ w.b ≠ w.d ∧ w.c ≠ w.d
    change Three.placement w at hf
    rcases hf with e|e|e <;> rw [e] <;> decide
  clear hf
  rcases four_cases hp with rfl|rfl|rfl|rfl <;>
    rcases four_cases hq with rfl|rfl|rfl|rfl <;> omega

theorem row_cap {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (t : ℕ) :
    ∃ P : ℕ, 0 < P ∧ P^1000000 ≤ n^877000 ∧
      ∀ p ∈ indices 8, slot n p = t → top n 8 p ∣ P := by
  have hn : 1 < n := by omega
  by_cases hex : ∃ p ∈ indices 8, slot n p = t
  · obtain ⟨p,hp,he⟩ := hex
    have hu := full_limits hij hj hbad hr
    have hl : low 9 1000000 n p ≤ 876999 := by
      rcases four_cases hp with rfl|rfl|rfl|rfl
      · exact hu.1
      · exact hu.2.1
      · exact hu.2.2.1
      exact hu.2.2.2
    refine ⟨top n 9 p,pow_pos (mem_filter.mp hp).2.pos _,?_,?_⟩
    · apply (Nat.le_pow_clog hn _).trans
      apply Nat.pow_le_pow_right (by omega)
      unfold low levelAt at hl
      omega
    intro q hq heq
    have hs : Three.placement (Quad.pack (slot n)) := by rw [slot_pack hij hj hbad]; exact hr
    obtain rfl := distinct hs hp hq (he.trans heq.symm)
    apply pow_dvd_pow
    exact Finset.sup_le fun s hs => le_sup (f:=fun r => (n-r).factorization p)
      (range_mono (by decide : 8 ≤ 9) hs)
  exact ⟨1,by decide,by rw [one_pow]; exact Nat.one_le_pow _ _ (by omega),
    fun p hp he => False.elim (hex ⟨p,hp,he⟩)⟩

end Erdos699.Peaks.Eight.Quartic025
