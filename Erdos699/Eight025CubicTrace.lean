module

public import Erdos699.Eight025CubicTraceValue
public import Erdos699.Eight025CubicSplit
public import Erdos699.Eight025CubicOrigin
public import Erdos699.Eight025QuarticForce
public import Erdos699.Eight025ConicThick

/-!
# Three fully supported triples cannot have collinear root sums

The origin supplies the extra divisor after the three complete rows.
On the fourth row we only need two large labels, with no assumption
on the number of primes there.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Cubic025
open Finset ShortSpan

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 10000
set_option maxRecDepth 10000

variable {n j t u v w : ℕ} {A B C : Tri}

private theorem tr_force (hij : 8 < j) (hj : j ≤ n/2)
    (ho : ordering t u v w) (ha : Supported n j t A) (hb : Supported n j u B)
    (hc : Supported n j v C) (htr : trace t u v A B C = 0)
    (hg : 2^150 < Nat.gcd n j) : test t u v A B C n j = 0 := by
  let P := test t u v A B C
  have hh : t < 8 ∧ u < 8 ∧ v < 8 := by unfold ordering at ho; omega
  have pay (r s : ℕ) (hr : r < 8) (hs : s ≤ r) (he : P r s = 0) :
      Nat.gcd (n-r) (j-s) ∣ (P n j).natAbs := by
    have h : ((Nat.gcd (n-r) (j-s) : ℕ) : ℤ) ∣ P n j - P r s :=
      tr_grid_dvd (by omega) (by omega)
    rw [he,sub_zero] at h
    exact Int.natAbs_dvd_natAbs.mpr h
  have h0 : Nat.gcd n j ∣ (P n j).natAbs := pay 0 0 (by decide) (by decide) (tr_zero ..)
  have row {r : ℕ} {T : Tri} (hr : r < 8) (h : Supported n j r T)
      (hx : P r T.a = 0) (hy : P r T.b = 0) (hz : P r T.c = 0) :
      n-r ∣ 420*(P n j).natAbs := by
    obtain ⟨⟨_,_,_⟩,_,_,_,hpay⟩ := h
    exact hpay _ (pay _ _ hr (by omega) hx) (pay _ _ hr (by omega) hy) (pay _ _ hr (by omega) hz)
  have h1 := row hh.1 ha (tr_t _ (by simp)) (tr_t _ (by simp)) (tr_t _ (by simp))
  have h2 := row hh.2.1 hb (tr_u _ (by simp)) (tr_u _ (by simp)) (tr_u _ (by simp))
  have h3 := row hh.2.2 hc tr_a tr_b (tr_c htr)
  have hB := tr_bound ho ha.1 hb.1 hc.1 (by omega : 7 ≤ n) le_rfl (by omega : j ≤ n)
  exact Int.natAbs_eq_zero.mp (cubic_zero hij hj ho hg h1 h2 h3 h0
    (hB.trans (Nat.mul_le_mul_right _ (by decide))))

theorem trace_absurd (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ho : ordering t u v w)
    (ha : Supported n j t A) (hb : Supported n j u B) (hc : Supported n j v C)
    (htr : trace t u v A B C = 0) : False := by
  have hw : w < 8 := by unfold ordering at ho; omega
  have hwm : w ∈ ({3,4,6,7} : Finset ℕ) := by
    unfold ordering at ho
    simp only [mem_insert,mem_singleton]
    omega
  have hn := tr_force hij hj ho ha hb hc htr
    ((by decide : 2^150 < 2^240).trans (Quartic025.gcd_origin hij hj hbad hr))
  have hroot (r s : ℕ) (hr : r < 8) (hs : s ≤ r) (h : 2^64 < Nat.gcd (n-r) (j-s)) :
      test t u v A B C r s = 0 := by
    apply Conic025.root_of_large hn (tr_grid_dvd (by omega : r ≤ n) (by omega : s ≤ j))
    exact (tr_bound ho ha.1 hb.1 hc.1 le_rfl (by omega) (by omega)).trans_lt
      (lt_trans (by decide : 2^50*7^3 < 2^64) h)
  have hp {s : ℕ} (hs : s ≤ w) := Conic025.thick_other hij hj hbad hw (Conic025.free hr hwm) hs
  obtain ⟨a,ha',_,hga⟩ := hp (Nat.zero_le _)
  obtain ⟨b,hb',hne,hgb⟩ := hp ha'
  have hA := hroot w a hw ha' ((Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (by decide : 64 < 2000)).trans hga)
  have hB := hroot w b hw hb' ((Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (by decide : 64 < 2000)).trans hgb)
  obtain ⟨e,f,hef,hf,hE,hF⟩ : ∃ e f : ℕ, e < f ∧ f ≤ w ∧
      test t u v A B C w e = 0 ∧ test t u v A B C w f = 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨b,a,h,ha',hB,hA⟩
    exact ⟨a,b,h,hb',hA,hB⟩
  have lift {X Y : ℤ} (h : test t u v A B C X Y = 0) :
      F t u v w A B e f C.a X Y = 0 := tr_transfer ho hc.1 hef hE hF h
  obtain ⟨z,hz,hz'⟩ := gcd_one hij hj hbad hr
  have hg : C.a ≤ v := hc.1.1.le.trans (hc.1.2.1.le.trans hc.1.2.2)
  refine impossible ho ha.1 hb.1 hc.1 hef hf hg hij hj (lift hn) (lift (tr_zero ..))
    ⟨z,hz,lift (hroot 1 z (by decide) hz hz')⟩ ?_ ?_
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    apply lift
    rcases hx with rfl|rfl|rfl
    · exact tr_a
    · exact tr_b
    exact tr_c htr
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  obtain ⟨_,h1,h2,h3,_⟩ := ha
  rcases hx with rfl|rfl|rfl <;> omega

end Erdos699.Peaks.Eight.Cubic025
