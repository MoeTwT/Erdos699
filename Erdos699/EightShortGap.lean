module

public import Erdos699.EightShortInterp
public import Erdos699.EightShortHeight
public import Erdos699.EightAdaptiveGap
public import Erdos699.EightGrowth
import all Erdos699.EightAdaptiveGap
import all Erdos699.EightGrowth

/-!
# At most three rows in one placement under explicit depth bounds

A common lower envelope of total mass 2.501 rules out m ≥ n^20.
Individual depths of at least one half let the full mass of the
smaller row enter the growth inequality. A total of at least 2.72
then gives n^2719 ≤ (m-n)^1000. Three such gaps exceed the span.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan
open Slots Nine Abs Polynomial Adaptive

set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1000000000

private theorem vanishes {n m r i : ℕ} {K : ℕ → ℕ} {A B D : ℤ[X]} (hn : 0 < n) (hlm : n^(r-(r/510+2)) ≤ m)
    (hl : let L := low 9 1000000 n; let M := low 9 1000000 m; let h := r-(r/510+2)
          2501000*h ≤ min (K 2*L 2) (h*M 2) + min (K 3*L 3) (h*M 3) +
            min (K 5*L 5) (h*M 5) + min (K 7*L 7) (h*M 7))
    (hv : ∀ p ∈ indices 8, ∃ s t : ℕ, s ≤ n ∧ t ≤ m ∧ top n 9 p ∣ n-s ∧ top m 9 p ∣ m-t ∧
      ∀ j < K p + (r/510+2), jet (form A B D t) s j = 0)
    (hi : i < (r/510+3)) (hu : (jet (form A B D m) n i).natAbs^1000000 < n^(2501000*(r-(r/510+2)))) :
    jet (form A B D m) n i = 0 := by
  by_contra hne
  have hd (p : ℕ) (hp : p ∈ indices 8) : factor n m K p ∣ (jet (form A B D m) n i).natAbs := by
    obtain ⟨s,t,hs,ht,h1,h2,hz⟩ := hv p hp
    exact factor_dvd hs ht h1 h2 hz hi
  have hprod := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (product_dvd hd)
  have fh (p : ℕ) (hp : 0 < p) := factor_lower K hn hp hlm
  have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (fh 2 (by decide)) (fh 3 (by decide))) (fh 5 (by decide))) (fh 7 (by decide))
  rw [← pow_add, ← pow_add, ← pow_add, ← mul_pow, ← mul_pow, ← mul_pow] at hh
  exact hu.not_ge ((Nat.pow_le_pow_right hn hl).trans
    (hh.trans (Nat.pow_le_pow_left hprod _)))

theorem exclude_large_span {n m j k : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hmin : 2501000 ≤ min (levels n).a (levels m).a + min (levels n).b (levels m).b +
      min (levels n).c (levels m).c + min (levels n).d (levels m).d)
    (hfar : n^20 ≤ m) : False := by
  have hn1 : 1 < n := by omega
  let r := Nat.log n m + 2
  have hr : 22 ≤ r := Nat.add_le_add_right (Nat.le_log_of_pow_le hn1 hfar) 2
  have hlm : n^(r-2) ≤ m := by
    rw [show r-2 = Nat.log n m by unfold r; omega]
    exact Nat.pow_log_le_self _ (by omega)
  have hum : m < n^(r-1) := by
    rw [show r-1 = Nat.log n m + 1 by unfold r; omega]
    exact Nat.lt_pow_succ_log_self hn1 m
  have hp : ∀ a, primeFor a ∈ indices 8 := by decide +kernel
  let s := fun a => n % (primeFor a)^3
  have hs (a : Fin 4) : s a < 8 := (abs_position hij hj hbad (hp a)).1
  let t := fun a => m % (primeFor a)^3
  have ht (a : Fin 4) : t a < 8 := (abs_position hik hk hbad' (hp a)).1
  obtain ⟨A,B,D,hA,hB,hD,ha,hb,hd,hne,hz⟩ := ShortSpan.interpolate hr s t hs ht
  have hn := large hij hj hbad
  apply ShortSpan.impossible hr hn hlm hA hB hD ha hb hd hne
  apply jet_dvd
  intro i hi
  let q := r-(r/510+2)
  have hlower : n^q ≤ m :=
    (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hn1) (by unfold q; omega : q ≤ r-2)).trans hlm
  refine vanishes (r:=r) (K:=fun _ => q) (Nat.zero_lt_of_lt hn1) hlower ?_ ?_ hi
    (ShortSpan.height hn hn1 hr hum hA hB hD ha hb hd i)
  · change 2501000*q ≤ min (q*(levels n).a) (q*(levels m).a) +
      min (q*(levels n).b) (q*(levels m).b) + min (q*(levels n).c) (q*(levels m).c) +
      min (q*(levels n).d) (q*(levels m).d)
    rw [Nat.mul_comm 2501000, ← mul_min_of_nonneg _ _ (Nat.zero_le q), ← mul_min_of_nonneg _ _ (Nat.zero_le q), ← mul_min_of_nonneg _ _ (Nat.zero_le q), ← mul_min_of_nonneg _ _ (Nat.zero_le q),
      ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ hmin
  intro p hp'
  obtain ⟨a,ha'⟩ : ∃ a : Fin 4, primeFor a = p := by
    rcases four_cases hp' with rfl|rfl|rfl|rfl <;> decide +kernel
  refine ⟨n % p^3, m % p^3, Nat.mod_le _ _, Nat.mod_le _ _,
    (abs_position hij hj hbad hp').2, (abs_position hik hk hbad' hp').2, ?_⟩
  rw [show q+(r/510+2) = r by unfold q; omega]
  simpa only [s,t,ha'] using hz a

private theorem span_of_chain {s : Finset ℕ} {P Q k Z : ℕ} (hq : 0 < Q) (hspan : Z*Q^k ≤ P^k)
    (hs : k < s.card) (hp : ∀ n ∈ s, 1 < n)
    (hg : ∀ n ∈ s, ∀ m ∈ s, n < m → n^P ≤ m^Q) :
    ∃ n ∈ s, ∃ m ∈ s, n^Z ≤ m := by
  let f := s.orderEmbOfFin rfl
  let z : Fin s.card := ⟨0,by omega⟩
  have hf (i : Fin s.card) : f i ∈ s := s.orderEmbOfFin_mem rfl i
  have h (i : ℕ) (hi : i < s.card) : (f z)^(P^i) ≤ (f ⟨i,hi⟩)^(Q^i) := by
    induction i with
    | zero => simp [z]
    | succ i ih =>
      have hlt : f ⟨i,by omega⟩ < f ⟨i+1,hi⟩ := f.strictMono (by exact Nat.lt_succ_self i)
      have ht := hg _ (hf _) _ (hf _) hlt
      rw [pow_succ P i, pow_mul, pow_succ Q i, Nat.mul_comm (Q^i), pow_mul]
      refine (Nat.pow_le_pow_left (ih (by omega)) P).trans ?_
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      exact Nat.pow_le_pow_left ht _
  refine ⟨f z,hf _,f ⟨k,hs⟩,hf _,?_⟩
  apply (Nat.pow_le_pow_iff_left (pow_ne_zero k hq.ne')).mp
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (hp _ (hf z))) hspan).trans (h k hs)

def Dense (x : Quad) : Prop :=
  500000 ≤ x.a ∧ 500000 ≤ x.b ∧ 500000 ≤ x.c ∧ 500000 ≤ x.d ∧ 2720000 ≤ x.sum

theorem separation {n m j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hlt : n < m) (heq : residues n 3 = residues m 3)
    (hx : Dense (levels n)) (hy : Dense (levels m)) :
    n^2719 ≤ (m-n)^1000 := by
  apply growth_of_sum hij hj hbad hik hk hbad' hlt heq
  have hu := levels_max (n:=n) (by omega)
  clear * - hu hx hy
  unfold Dense Quad.sum at hx hy
  unfold Quad.LE at hu
  omega

theorem at_most_three {s : Finset ℕ} {w lo : Quad}
    (hl : 2501000 ≤ lo.sum)
    (hr : ∀ n ∈ s, residues n 3 = w)
    (hb : ∀ n ∈ s, lo.LE (levels n) ∧ Dense (levels n))
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ 3 := by
  have hg (n : ℕ) (hn : n ∈ s) (m : ℕ) (hm : m ∈ s) (hlt : n < m) : n^2719 ≤ m^1000 := by
    obtain ⟨j,hij,hj,h₁⟩ := hbad n hn
    obtain ⟨k,hik,hk,h₂⟩ := hbad m hm
    exact (separation hij hj h₁ hik hk h₂ hlt ((hr n hn).trans (hr m hm).symm)
      (hb n hn).2 (hb m hm).2).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have hp (n : ℕ) (hn : n ∈ s) : 1 < n := by
    obtain ⟨j,hij,hj,_⟩ := hbad n hn
    omega
  by_contra! hs
  obtain ⟨n,hn,m,hm,h⟩ := span_of_chain (by decide : 0 < 1000)
    (by decide : 20*1000^3 ≤ 2719^3) hs hp hg
  obtain ⟨j,hij,hj,h₁⟩ := hbad n hn
  obtain ⟨k,hik,hk,h₂⟩ := hbad m hm
  refine exclude_large_span hij hj h₁ hik hk h₂ ?_ h
  have hx := (hb n hn).1
  have hy := (hb m hm).1
  clear * - hl hx hy
  unfold Quad.LE at hx hy
  unfold Quad.sum at hl
  omega

end Erdos699.Peaks.Eight.ShortSpan
