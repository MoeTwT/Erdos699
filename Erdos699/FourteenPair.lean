module

public import Erdos699.SevenJointPade
import all Erdos699.SevenJointPade

/-!
# Joint Padé bounds for the six primes below fourteen

The forms and all numerical checks are shared with the seventh column.
We only change the length of the numerator interval and specialize each
side to a single prime. One verified sum yields many disjunctive bounds.
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen
open Slots Erdos699.Seven.JointPade

def level (d n p : ℕ) : ℕ := Nat.clog n (top n 14 p ^ d)

theorem level_max {n : ℕ} (hn : 14 ≤ n) (d p : ℕ) : level d n p ≤ d := by
  obtain ⟨i,hi,hd⟩ := locate (by decide : 1 ≤ 14) n p
  exact Nat.clog_le_of_le_pow
    (Nat.pow_le_pow_left ((Nat.le_of_dvd (by omega : 0 < n-i) hd).trans (Nat.sub_le _ _)) _)

private def clipped (d n w : ℕ) (c : Cost) : ℕ :=
  min (w * (level d n c.p - 1)) c.cap

private theorem contributes {n H K e d g w k : ℕ} {c : Cost}
    (hn : 0 < n) (hH : 0 < H) (hK : 0 < K) (hk : H^k ≤ K*n^g) (hc : c.ok H e (d*g)) :
    ∃ R : ℕ, Supply H K k (d*g) (clipped d n w c) c.cap R ∧
      R ∣ c.base^(e*(k+1)+1) ∧ R ∣ top n 14 c.p ^ w := by
  obtain ⟨hp,hf⟩ := hc
  have hfull := Erdos699.Seven.Bits.le_of_test hf
  let m := e*(k+1)+1
  have h₁ : Supply H K k (d*g) (clipped d n w c) c.cap (c.base^m) := by
    unfold Supply
    calc
      _ ≤ (H^k)^c.cap := Nat.pow_le_pow_right (pow_pos hH _) (min_le_right _ _)
      _ = (H^c.cap)^k := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ ((c.base^e)^(d*g))^k := Nat.pow_le_pow_left hfull _
      _ = (c.base^(e*k))^(d*g) := by rw [pow_mul c.base, ← pow_mul, Nat.mul_comm _ k, pow_mul]
      _ ≤ (c.base^m)^(d*g) := by
        apply Nat.pow_le_pow_left
        apply Nat.pow_le_pow_right (show 0 < c.base from pow_pos hp _)
        unfold m
        rw [Nat.mul_succ]
        omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos hK _)
  have h₂ : Supply H K k (d*g) (clipped d n w c) c.cap (top n 14 c.p^w) := by
    have ht : 0 < top n 14 c.p ^ d := pow_pos (pow_pos hp _) _
    have hl : n^(level d n c.p - 1) ≤ top n 14 c.p ^ d := by
      by_cases h : 0 < level d n c.p
      · exact (Nat.pow_lt_of_lt_clog (show level d n c.p - 1 < level d n c.p by omega)).le
      · rw [show level d n c.p = 0 by omega, Nat.zero_sub, pow_zero]
        exact ht
    unfold Supply
    calc
      _ ≤ (K*n^g)^(clipped d n w c) := Nat.pow_le_pow_left hk _
      _ = (n^g)^(clipped d n w c) * K^(clipped d n w c) := by rw [mul_pow, Nat.mul_comm]
      _ ≤ (top n 14 c.p^w)^(d*g) * K^c.cap := by
        refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hK (min_le_right _ _))
        apply (Nat.pow_le_pow_right (pow_pos hn g) (show clipped d n w c ≤ w*(level d n c.p-1)
          from min_le_left _ _)).trans
        rw [← pow_mul, show g*(w*(level d n c.p-1)) = (level d n c.p-1)*(w*g) by ring,
            pow_mul]
        apply (Nat.pow_le_pow_left hl _).trans
        rw [← pow_mul, ← pow_mul, show d*(w*g) = w*(d*g) by ring]
  change ∃ R : ℕ, Supply H K k (d*g) (clipped d n w c) c.cap R ∧
    R ∣ c.base^m ∧ R ∣ top n 14 c.p ^ w
  rw [Cost.base, ← pow_mul, top, ← pow_mul]
  rw [Cost.base, ← pow_mul] at h₁
  rw [top, ← pow_mul] at h₂
  rcases le_total (c.u*m) (depth n 14 c.p*w) with h | h
  · exact ⟨_,h₁,dvd_refl _,pow_dvd_pow _ h⟩
  · exact ⟨_,h₂,pow_dvd_pow _ h,dvd_refl _⟩

private theorem produce {r : Seed} {d g h P Q caps n e w : ℕ} {c : Cost}
    (hn : 0 < n) (hr : r.numeric d g h P Q caps)
    (hc : c.ok r.H e (d*g)) :
    ∃ R : ℕ, Supply r.H r.K (r.idx n g) (d*g) (clipped d n w c) c.cap R ∧
      R ∣ c.base^(e*(r.idx n g+1)+1) ∧ R ∣ top n 14 c.p ^ w := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hh,_,_,_,_,_,_,hk,_⟩ := hr
  exact contributes hn (by omega) hk
    (Nat.pow_log_le_self r.H (Nat.mul_pos hk (pow_pos hn g)).ne') hc

theorem pair_sum {n d h : ℕ} (r : Erdos699.Seven.JointPade.Pair) (hn : 2^h ≤ n) (hn14 : 14 ≤ n)
    (hr : r.numeric d h) (hc : r.seed.common) :
    min (level d n r.left.p - 1) r.left.cap + min (level d n r.right.p - 1) r.right.cap < r.seed.C := by
  obtain ⟨hs,hl,hr⟩ := hr
  obtain ⟨R,hR,hRA,hRX⟩ := produce (w := 1) (by omega : 0 < n) hs hl
  obtain ⟨S,hS,hSB,hSY⟩ := produce (w := 1) (by omega : 0 < n) hs hr
  rw [pow_one] at hRX hSY
  simp only [clipped, one_mul] at hR hS
  obtain ⟨i,hi,hX⟩ := locate (by decide : 1 ≤ 14) n r.left.p
  obtain ⟨j,hj,hY⟩ := locate (by decide : 1 ≤ 14) n r.right.p
  exact Seed.separate hn hs hc (by omega : 0 < n-j)
    (by rw [pow_one]; omega) (by omega : n-i ≤ n-j+33) (by omega)
    (hR.mul hS) hRA hSB (hRX.trans hX) (hSY.trans hY)

theorem pair_edge {n d h u v : ℕ} (r : Erdos699.Seven.JointPade.Pair) (hn : 2^h ≤ n) (hn14 : 14 ≤ n)
    (hr : r.numeric d h) (hc : r.seed.common)
    (hedge : r.seed.C ≤ min u r.left.cap + min v r.right.cap) :
    level d n r.left.p ≤ u ∨ level d n r.right.p ≤ v := by
  have hm := pair_sum r hn hn14 hr hc
  by_contra! hbad
  exact (not_lt_of_ge (hedge.trans (Nat.add_le_add (min_le_min (by omega) le_rfl)
    (min_le_min (by omega) le_rfl)))) hm

end Erdos699.Peaks.Fourteen
