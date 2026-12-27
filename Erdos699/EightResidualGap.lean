module

public import Erdos699.EightResidualBounds
public import Erdos699.EightCommonWeights
public import Erdos699.EightGrowth
public import Erdos699.EightAbsProfile
import all Erdos699.EightGrowth
import all Erdos699.EightResidualBounds

/-!
# Separation of two rows from the union of 2061 and 2071

Only the prime 5 changes position. Even after dropping this prime,
the product of the three common powers forces a superquadratic gap.
When the positions agree, use all four powers.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Residual
open Slots Nine
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1000000000

def eitherOrder (n : ℕ) : Prop :=
  residues n 3 = ⟨2,0,6,1⟩ ∨ residues n 3 = ⟨2,0,7,1⟩

def ranges (x : Quad) : Prop :=
  Quad.LE ⟨388473,763120,271845,672235⟩ x ∧
  x.LE ⟨676110,999999,704635,999999⟩ ∧
  2112000 ≤ x.a + x.b + x.d ∧
  167999710 ≤ 68*(x.a+x.b+x.d) + 38*x.c

theorem ranges_of_order {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : eitherOrder n) : ranges (levels n) := by
  obtain ⟨pos,ht,hd,hw⟩ := positions hij hj hbad (rfl : residues n 3 = residues n 3)
  have hlow : Quad.LE ⟨388473,763120,271845,672235⟩ (levels n) := by
    have hle := vector_le n j pos
    rcases hr with h|h
    · have h₆ := residual2061 hij hj hbad ht hd (hw.trans h)
      simp only [Quad.LE] at h₆ hle ⊢
      omega
    · have h₇ := residual2071 hij hj hbad ht hd (hw.trans h)
      simp only [Quad.LE] at h₇ hle ⊢
      omega
  have hcap : (levels n).LE ⟨676110,999999,704635,999999⟩ := by
    have ha : (levels n).a ≤ 676110 ∨ (levels n).b ≤ 747321 :=
      Grid.edge (p:=2) (q:=3) (large hij hj hbad) (by omega)
        (by decide) (by decide) (by decide +kernel)
    have hc : (levels n).b ≤ 758110 ∨ (levels n).c ≤ 704635 :=
      Grid.edge (p:=3) (q:=5) (large hij hj hbad) (by omega)
        (by decide) (by decide) (by decide +kernel)
    have hm := levels_max (show 9 ≤ n by omega)
    simp only [Quad.LE] at hlow hm ⊢
    omega
  refine ⟨hlow,hcap,?_,?_⟩
  · have hbc : (levels n).b ≤ 822612 ∨ (levels n).c ≤ 565526 :=
      Grid.edge (p:=3) (q:=5) (large hij hj hbad) (by omega)
        (by decide) (by decide) (by decide +kernel)
    obtain ⟨h6,h7⟩ := CommonPeaks.lower_cases hij hj hbad
    rcases hr with h|h
    · have h' := (h6 h).2
      simp only [Quad.dot,Quad.LE] at h' hlow hcap
      omega
    · have h' := (h7 h).2
      simp only [Quad.dot,Quad.LE] at h' hlow hcap
      omega
  · obtain ⟨F,hF,hb,hv⟩ := P80.witness hij hj
    have h := Eight.numerical (M:=444) (E:=168) (C:=4800) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hw] at h
    rcases hr with e|e
    · rw [e] at h
      change 168000000 ≤ Quad.dot ⟨68,68,38,68⟩ (levels n) + 242 + 48 at h
      simp only [Quad.dot] at h
      omega
    · rw [e] at h
      change 168000000 ≤ Quad.dot ⟨68,68,34,68⟩ (levels n) + 238 + 48 at h
      simp only [Quad.dot] at h
      omega

private theorem three {x y : Quad} (hx : ranges x) (hy : ranges y) :
    1000000*19 < min (9*x.a) (19*y.a) + min (9*x.b) (19*y.b) + min (9*x.d) (19*y.d) := by
  simp only [ranges, Quad.LE] at hx hy
  omega

private theorem four {x y : Quad} (hx : ranges x) (hy : ranges y) :
    1000000*259 < min (100*x.a) (259*y.a) + min (100*x.b) (259*y.b) +
      min (100*x.c) (259*y.c) + min (100*x.d) (259*y.d) := by
  simp only [ranges, Quad.LE] at hx hy
  omega

theorem gap {n m j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hlt : n < m) (hn : eitherOrder n) (hm : eitherOrder m) :
    n^19 ≤ (m-n)^9 := by
  have hd (p : ℕ) (hp : p ∈ indices 8) (h : n % p^3 = m % p^3) :
      commonPower n m p ∣ m-n := by
    apply (Nat.modEq_iff_dvd' hlt.le).mp
    change n % commonPower n m p = m % commonPower n m p
    rw [← Nat.mod_mod_of_dvd n (show commonPower n m p ∣ top n 9 p from
          pow_dvd_pow p (min_le_left _ _)),
        ← Nat.mod_mod_of_dvd m (show commonPower n m p ∣ top m 9 p from
          pow_dvd_pow p (min_le_right _ _)),
        growth_mod hij hj hbad hp, growth_mod hik hk hbad' hp, h]
  have hc {p q : ℕ} (h : Nat.Coprime p q) :
      Nat.Coprime (commonPower n m p) (commonPower n m q) := h.pow _ _
  have he (f : Quad → ℕ) (h : f ⟨2,0,6,1⟩ = f ⟨2,0,7,1⟩) :
      f (residues n 3) = f (residues m 3) := by
    rcases hn with h1|h1 <;> rcases hm with h2|h2 <;> rw [h1,h2] <;> first | exact h | exact h.symm
  have h2 := hd 2 (by decide) (he Quad.a rfl)
  have h23 := (hc (by decide : Nat.Coprime 2 3)).mul_dvd_of_dvd_of_dvd
    h2 (hd 3 (by decide) (he Quad.b rfl))
  have hc7 : Nat.Coprime (commonPower n m 2 * commonPower n m 3) (commonPower n m 7) :=
    Nat.coprime_mul_iff_left.mpr ⟨hc (by decide),hc (by decide)⟩
  have hD : 0 < m-n := by omega
  have hu := Nat.le_of_dvd hD
    (hc7.mul_dvd_of_dvd_of_dvd h23 (hd 7 (by decide) (he Quad.d rfl)))
  have hbig : 1 < m-n := by
    have h8 : 2^3 ∣ m-n := (Nat.modEq_iff_dvd' hlt.le).mp (he Quad.a rfl)
    exact lt_of_lt_of_le (by decide) (Nat.le_of_dvd hD h8)
  have hs := three (ranges_of_order hij hj hbad hn) (ranges_of_order hik hk hbad' hm)
  by_contra! h
  have hl (p : ℕ) (hp : 0 < p) := common_lower hp hD h.le (Nat.sub_le m n)
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul (hl 2 (by decide)) (hl 3 (by decide))) (hl 7 (by decide))
  rw [← pow_add, ← pow_add, ← mul_pow, ← mul_pow] at hprod
  exact (Nat.pow_lt_pow_right hbig hs).not_ge (hprod.trans (Nat.pow_le_pow_left hu _))

theorem same_gap {n m j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hlt : n < m) (hn : eitherOrder n) (heq : residues n 3 = residues m 3) :
    n^259 ≤ (m-n)^100 := by
  have hm : eitherOrder m := by unfold eitherOrder; rw [← heq]; exact hn
  exact growth_of_sum hij hj hbad hik hk hbad' hlt heq
    (four (ranges_of_order hij hj hbad hn) (ranges_of_order hik hk hbad' hm))

end Erdos699.Peaks.Eight.Residual
