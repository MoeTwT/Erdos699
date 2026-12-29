module

public import Erdos699.EightOccupiedLevel
import all Erdos699.EightPeakTable

/-!
# The occupied rows of 5102

Pair bounds exclude five of the six possible pairs of small singleton
rows. Thus any positive row orders whose singleton rows meet the local
bound sum to at least six, with a unique profile at equality.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset Slots Nine Nine.Combine Residual PeakBoundary

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 1500000

variable {n j : ℕ}

private theorem capped_pair {P Q : Prop} {A B a b c d k : ℕ}
    (ha : P → a ≤ A) (hb : Q → b ≤ B) (hc : min A c + min B d < k)
    (hk : k ≤ min a c + min b d) : ¬ (P ∧ Q) := by
  rintro ⟨hp,hq⟩
  exact hc.not_ge (hk.trans (Nat.add_le_add (min_le_min_right c (ha hp))
    (min_le_min_right d (hb hq))))

/-- The only pair left is offsets 1 and 2, carrying primes 3 and 7. -/
theorem occupied_singleton_pairs (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    ¬ (smallSingleton n j 5 ∧ smallSingleton n j 1) ∧
    ¬ (smallSingleton n j 5 ∧ smallSingleton n j 0) ∧
    ¬ (smallSingleton n j 5 ∧ smallSingleton n j 2) ∧
    ¬ (smallSingleton n j 1 ∧ smallSingleton n j 0) ∧
    ¬ (smallSingleton n j 0 ∧ smallSingleton n j 2) := by
  have hw := (slot_pack hij hj hbad).trans hr
  have h2 : smallSingleton n j 5 → 748013 ≤ (levels n).a :=
    occupied_singleton_level (p:=2) (t:=5) hij hj hbad hr (by decide) (congrArg Quad.a hw)
  have h3 : smallSingleton n j 1 → 756001 ≤ (levels n).b :=
    occupied_singleton_level (p:=3) (t:=1) hij hj hbad hr (by decide) (congrArg Quad.b hw)
  have h5 : smallSingleton n j 0 → 757998 ≤ (levels n).c :=
    occupied_singleton_level (p:=5) (t:=0) hij hj hbad hr (by decide) (congrArg Quad.c hw)
  have h7 : smallSingleton n j 2 → 754004 ≤ (levels n).d :=
    occupied_singleton_level (p:=7) (t:=2) hij hj hbad hr (by decide) (congrArg Quad.d hw)
  have hn := CyclicEight.order5102_large hij hj hbad hr
  have h25 := row765 (large hij hj hbad)
  have h27 := row770 (large hij hj hbad)
  simp only [Row.holds, Row.value, one_mul, zero_mul, min_self,
    Nat.add_zero] at h25 h27
  exact ⟨capped_pair h2 h3 (bound23 hn) (by decide),
    capped_pair h2 h5 h25 (by decide),
    capped_pair h2 h7 h27 (by decide),
    capped_pair h3 h5 (bound35high hn) (by decide),
    capped_pair h5 h7 (boundH829 hn) (by decide)⟩

theorem occupied_six_shape (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (M : ℕ → ℕ)
    (hM : ∀ t ∈ ({0,1,2,5} : Finset ℕ), 1 ≤ M t ∧ (M t = 1 → smallSingleton n j t)) :
    6 ≤ ∑ t ∈ ({0,1,2,5} : Finset ℕ), M t ∧
      ((∑ t ∈ ({0,1,2,5} : Finset ℕ), M t) = 6 →
        M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 5 = 2) := by
  obtain ⟨h51,h50,h52,h10,h02⟩ := occupied_singleton_pairs hij hj hbad hr
  obtain ⟨a,ha⟩ := hM 0 (by decide)
  obtain ⟨b,hb⟩ := hM 1 (by decide)
  obtain ⟨c,hc⟩ := hM 2 (by decide)
  obtain ⟨d,hd⟩ := hM 5 (by decide)
  have e51 : ¬ (M 5 = 1 ∧ M 1 = 1) := fun h => h51 ⟨hd h.1,hb h.2⟩
  have e50 : ¬ (M 5 = 1 ∧ M 0 = 1) := fun h => h50 ⟨hd h.1,ha h.2⟩
  have e52 : ¬ (M 5 = 1 ∧ M 2 = 1) := fun h => h52 ⟨hd h.1,hc h.2⟩
  have e10 : ¬ (M 1 = 1 ∧ M 0 = 1) := fun h => h10 ⟨hb h.1,ha h.2⟩
  have e02 : ¬ (M 0 = 1 ∧ M 2 = 1) := fun h => h02 ⟨ha h.1,hc h.2⟩
  clear * - a b c d e51 e50 e52 e10 e02
  simp
  omega

theorem occupied_six (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (M : ℕ → ℕ)
    (hM : ∀ t ∈ ({0,1,2,5} : Finset ℕ), 1 ≤ M t ∧ (M t = 1 → smallSingleton n j t)) :
    6 ≤ ∑ t ∈ ({0,1,2,5} : Finset ℕ), M t :=
  (occupied_six_shape hij hj hbad hr M hM).1

end Erdos699.Peaks.Eight.Solo
