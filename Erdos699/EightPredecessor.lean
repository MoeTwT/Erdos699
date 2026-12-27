module

public import Erdos699.EightShiftMass2110
import all Erdos699.EightPrimeIndexMass
import all Erdos699.EightRamp
import Erdos699.EightRowFactors
import Erdos699.EightEarlyWeighted
import Erdos699.EightAPBridge

/-!
# Growth at the predecessor of each lower index

Omit the factor (x−1)^4 from the two descending ramps. At each large
prime the missing power belongs to the common part of x−1 and the
preceding row's seventh coefficient. The total weight is 52 and the
remaining product has degree 26.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Nine Finset

set_option maxHeartbeats 6000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 1000000000

namespace Predecessor

private def weight (s : ℕ) := 10-s
private def left (s : ℕ) := if s = 1 then 0 else 5-s
private def right (s : ℕ) := 5-s

private theorem mass_contribution {n x p t : ℕ} (hn : 8 ≤ n) (hx : x ≤ n)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose x))
    (hF : 0 < shiftMass n (x-1) ^ 4 * (block x left * block (n-x) right))
    (hp : p.Prime) (hpi : 8 ≤ p) (ht : t < 8) (hd : top n 8 p ∣ n-t) :
    weight t * depth n 8 p ≤
      (shiftMass n (x-1) ^ 4 * (block x left * block (n-x) right)).factorization p := by
  let k := depth n 8 p
  change weight t * k ≤ _
  by_cases hzero : k = 0
  · simp [hzero]
  have hk := Nat.pos_of_ne_zero hzero
  have hp8 : 8 < p := lt_of_le_of_ne hpi (by rintro rfl; exact absurd hp (by decide))
  have hq : 8 < p^k := hp8.trans_le (Nat.le_self_pow hzero p)
  have hres : n % p^k = t :=
    Eq.trans ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hd).symm
      (Nat.mod_eq_of_lt (ht.trans hq))
  have hn8 : p ∣ n.choose 8 := E699B3.dvd_choose_of_digit hp hn hk
    (by rw [hres,Nat.mod_eq_of_lt hq]; exact ht)
  let u := x % p^k
  have hu : u ≤ t := by
    by_contra! h
    exact hbad ⟨p,hp,hpi,Nat.dvd_gcd hn8
      (E699B3.dvd_choose_of_digit hp hx hk (hres.trans_lt h))⟩
  let extra := if u = 1 then 4 else 0
  have he : (p^k)^extra ∣ shiftMass n (x-1) ^ 4 := by
    unfold extra
    split
    · rename_i h
      exact pow_dvd_pow_of_dvd
        (PrimeIndex.mass_slot hn hp hpi ht (by omega) hk hd
          (by rw [← h]; exact Nat.dvd_sub_mod x)) _
    · rw [pow_zero]; exact one_dvd _
  have hwt : weight t ≤ extra + (left u + right (t-u)) := by
    unfold extra weight left right
    split_ifs <;> omega
  have hxu : u ≡ x [MOD p^k] := Nat.mod_modEq _ _
  have hyv : t-u ≡ n-x [MOD p^k] := by
    apply Nat.ModEq.add_left_cancel hxu
    rw [Nat.add_sub_of_le hu, Nat.add_sub_of_le hx]
    exact (Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hd
  apply (hp.pow_dvd_iff_le_factorization hF.ne').mp
  rw [Nat.mul_comm, pow_mul]
  apply dvd_trans (pow_dvd_pow (p^k) hwt)
  rw [pow_add, pow_add]
  exact mul_dvd_mul he (mul_dvd_mul (block_dvd (hu.trans_lt ht) hxu left)
    (block_dvd ((Nat.sub_le _ _).trans_lt ht) hyv right))

private theorem mass_product {n j x : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hx : x = j ∨ x = n-j)
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p) :
    n^26 ≤ 2^520 * (∏ p ∈ indices 9, top n 9 p ^ weight (pos p)) * shiftMass n (x-1) ^ 4 := by
  have he : n.choose x = n.choose j := by
    rcases hx with rfl|rfl
    · rfl
    · exact Nat.choose_symm (by omega)
  have hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose x) := by
    rwa [he]
  let F := block x left * block (n-x) right
  have hF : 0 < F := Nat.mul_pos (block_pos (by omega) _) (block_pos (by omega) _)
  have hm0 : 0 < shiftMass n (x-1) := Nat.pos_of_dvd_of_pos (shiftMass_dvd (by omega))
    (Nat.gcd_pos_of_pos_left (x-1) (Nat.choose_pos (by omega)))
  have hMF := Nat.mul_pos (pow_pos hm0 4) hF
  have hb : F ≤ n^26 := by
    have h1 := block_upper (m:=left) (by omega : x ≤ n)
      (by decide +kernel : ∑ s ∈ range 8, left s = 11)
    have h2 := block_upper (m:=right) (Nat.sub_le n x)
      (by decide +kernel : ∑ s ∈ range 8, right s = 15)
    exact (Nat.mul_le_mul h1 h2).trans_eq (pow_add n 11 15).symm
  have hm : ∑ s ∈ range 8, weight s = 52 := by decide +kernel
  have hv (p t : ℕ) := @mass_contribution n x p t (by omega) (by omega) hbad' hMF
  have hl := sizes (b:=11) (m:=weight) (by omega) hm hMF
    (hv 11 (pos 11) (by decide) (by decide) (ht 11) (hd 11)) hv ht hd
  rw [toll_eq, show (indices 8).filter (· ≠ 11) = indices 9 by decide +kernel] at hl
  have hn : n^52 ≤ 2^52 * block n weight := by
    rw [← hm, block, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    apply prod_le_prod
    intro s hs
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by have := mem_range.mp hs; omega) _
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < n) 26)
  have hu : (∏ p ∈ indices 9, top n 8 p ^ weight (pos p)) ≤
      ∏ p ∈ indices 9, top n 9 p ^ weight (pos p) := by
    apply prod_le_prod
    intro p hp
    apply Nat.pow_le_pow_left
    apply Nat.pow_le_pow_right (mem_filter.mp hp).2.pos
    exact Finset.sup_le (fun s hs => le_sup (f:=fun t => (n-t).factorization p)
      (range_mono (by decide : 8 ≤ 9) hs))
  calc
    _ = n^52 := (pow_add n 26 26).symm
    _ ≤ 2^52 * (shiftMass n (x-1)^4 * F * (420^52 * ∏ p ∈ indices 9, top n 8 p ^ weight (pos p))) :=
      hn.trans (Nat.mul_le_mul_left _ hl)
    _ ≤ 2^52 * (shiftMass n (x-1)^4 * n^26 * (420^52 * ∏ p ∈ indices 9, top n 9 p ^ weight (pos p))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) (Nat.mul_le_mul_left _ hu))
    _ = (2^52 * 420^52) * (∏ p ∈ indices 9, top n 9 p ^ weight (pos p)) *
        shiftMass n (x-1)^4 * n^26 :=
      (show ∀ a b c d e : ℕ, a * (b*c * (d*e)) = a*d*e*b*c by intros; ring) _ _ _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by decide +kernel)))

private def caps : List Quad :=
  [⟨7,8,9,10⟩, ⟨7,8,10,9⟩, ⟨7,9,8,10⟩, ⟨7,9,10,8⟩, ⟨7,10,8,9⟩, ⟨7,10,9,8⟩,
   ⟨8,7,9,10⟩, ⟨8,7,10,9⟩, ⟨8,9,7,10⟩, ⟨8,9,10,7⟩, ⟨8,10,7,9⟩, ⟨8,10,9,7⟩,
   ⟨9,7,8,10⟩, ⟨9,7,10,8⟩, ⟨9,8,7,10⟩, ⟨9,8,10,7⟩, ⟨9,10,7,8⟩, ⟨9,10,8,7⟩,
   ⟨10,7,8,9⟩, ⟨10,7,9,8⟩, ⟨10,8,7,9⟩, ⟨10,8,9,7⟩, ⟨10,9,7,8⟩, ⟨10,9,8,7⟩]

private theorem checked : ∀ w ∈ concentrated, (w.map weight).sum ≤ 40 ∧
    (w = ⟨2,1,1,0⟩ ∨ ∃ v ∈ caps, (w.map weight).LE v) := by
  decide +kernel

private theorem sharp_cap_bound {v z : Quad} (hv : v ∈ caps)
    (hp : pairedBounds z) (hm : z.LE ⟨999999,999999,999999,999999⟩)
    (hs : z.sum ≤ 2928084)
    (ht : z.a+z.c+z.d ≤ 2318000) (hu : z.a+z.b+z.c ≤ 2322000)
    (hw : 9*z.a+10*z.b+5*z.c+10*z.d ≤ 25330000 ∧
          5*z.a+10*z.b+9*z.c+10*z.d ≤ 25330000) :
    v.dot z ≤ 25459200 := by
  simp only [pairedBounds, Quad.LE, Quad.sum] at hp hm hs
  simp only [caps, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [Quad.dot]; omega

private theorem sharp_upper {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p) :
    let w := (Quad.pack pos).map weight
    w.dot (levels n) + w.sum ≤ 25459240 := by
  let w := (Quad.pack pos).map weight
  obtain ⟨hs,he⟩ := checked _ (concentrated_cover hij hj hbad ht hd)
  have hm := levels_max (by omega : 9 ≤ n)
  have hdot : w.dot (levels n) ≤ 25459200 := by
    rcases he with hc|⟨v,hv,hw⟩
    · have h3 := ninth_dvd hij hj hbad (p:=3) (by decide) (ht 3) (hd 3)
      have h5 := ninth_dvd hij hj hbad (p:=5) (by decide) (ht 5) (hd 5)
      rw [show pos 3 = 1 from congrArg Quad.b hc] at h3
      rw [show pos 5 = 1 from congrArg Quad.c hc] at h5
      have hbc : (levels n).b + (levels n).c < 1000000 := by
        have hl := collision_low (i:=9) (s:={3,5}) (by omega : 1 < n)
          (by decide : 0 < 1000000) (by decide)
          (by
            intro p hp
            simp only [mem_insert, mem_singleton] at hp
            rcases hp with rfl|rfl
            · exact h3
            · exact h5)
        simpa only [sum_insert (by decide : 3 ∉ ({5} : Finset ℕ)), sum_singleton,
          levels, Quad.pack] using hl
      have hw' : w = ⟨8,9,9,10⟩ := by unfold w; rw [hc]; rfl
      have had := (paired_bounds hij hj hbad).2.2.2.1
      rw [hw']
      simp only [Quad.dot, Quad.LE] at hm ⊢
      omega
    · have hle : w.dot (levels n) ≤ v.dot (levels n) := by
        simpa only [Quad.dot, Nat.mul_comm, w] using Quad.dot_mono (levels n) hw
      refine hle.trans ?_
      have hn14 : 14 ≤ n := by omega
      have hn := large hij hj hbad
      have tr := triples_sharp hn hn14
      have heq (p : ℕ) (hp : p ∈ indices 8) : low 8 1000000 n p = low 9 1000000 n p := by
        unfold low levelAt top
        rw [ninth_eq hij hj hbad hp (ht p) (hd p)]
      dsimp only at tr
      rw [heq 2 (by decide), heq 3 (by decide), heq 5 (by decide), heq 7 (by decide)] at tr
      exact sharp_cap_bound hv (paired_bounds hij hj hbad) hm (sum_sharp hn hn14)
        tr.2.2.1 tr.1 (weighted_37 hn hn14)
  change w.sum ≤ 40 at hs
  change w.dot (levels n) + w.sum ≤ 25459240
  omega

private theorem mass_scale {n M : ℕ} (hn : 0 < n) {pos : ℕ → ℕ}
    (hb : n^26 ≤ 2^520 * (∏ p ∈ indices 9, top n 9 p ^ weight (pos p)) * M^4)
    (hs : M^8 ≤ n) :
    n^204 ≤ 2^4160 * ∏ p ∈ indices 9, top n 9 p ^ (8 * weight (pos p)) := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hn 4)
  calc
    _ = (n^26)^8 := by rw [← pow_add, ← pow_mul]
    _ ≤ (2^520 * (∏ p ∈ indices 9, top n 9 p ^ weight (pos p)) * M^4)^8 :=
      Nat.pow_le_pow_left hb _
    _ = 2^4160 * (∏ p ∈ indices 9, top n 9 p ^ (8 * weight (pos p))) * (M^8)^4 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 4 8, pow_mul M, ← prod_pow]
      simp_rw [← pow_mul, Nat.mul_comm (weight _) 8]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)

end Predecessor

/-- Each predecessor shares a factor whose eighth power exceeds the row
with the seventh coefficient of the preceding row, using primes above 7. -/
theorem predecessor_shift_power {n j x : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hx : x = j ∨ x = n-j) : n < (shiftMass n (x-1))^8 := by
  by_contra! h
  choose pos ht hd using fun p => locate (by decide : 1 ≤ 8) n p
  have hb := Predecessor.mass_product hij hj hbad hx ht hd
  have hs := Predecessor.mass_scale (by omega) hb h
  have hl := weight_lower (D:=204) (B:=4160) (pos:=pos) (m:=fun t => 8 * Predecessor.weight t)
    (large hij hj hbad) (by omega) hs
  have hu := Predecessor.sharp_upper hij hj hbad ht hd
  simp only [Quad.dot, Quad.map, Quad.sum, Nat.mul_assoc] at hl hu
  omega

end Erdos699.Peaks.Eight
