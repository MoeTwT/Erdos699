module

public import Erdos699.PadeBound
public import Erdos699.Peaks

/-!
# A saving of one third from three pairs

The consecutive seeds are 17,16 and 243,242 and 50,49. Their corresponding
powers at distinct primes are 17,16 and 243,121 and 25,49. The estimates
use only integer powers and natural logarithms rounded down to integers
in the indicated bases.
-/

@[expose] public section

namespace Erdos699.Peaks

def threshold (H R n : ℕ) := R ^ (2 * Nat.log H n + 5)

private theorem limit {n A B p q a b P Q H R : ℕ}
    (hn : 34 ≤ n) (ha : A = B+1) (hb : 0 < B) (hpa : P ∣ A) (hqb : Q ∣ B)
    (hH : (7*A)*H ≤ (P*Q)^2) (hB : B^2 ≤ H)
    (hcost : 66 * B * (B^2)^2 + 2*H^2 ≤ (P*Q)*H^2)
    (hh : 1 < H) (hN : H ≤ n) (hp : 0 < p) (hq : 0 < q)
    (hpP : p^a = P) (hqQ : q^b = Q) (hpr : P ≤ R) (hqr : Q ≤ R) :
    limited n (p,q,threshold H R n) := by
  by_contra hh'
  change ¬ (peak n p ≤ threshold H R n ∨ peak n q ≤ threshold H R n) at hh'
  push Not at hh'
  obtain ⟨r, hr, h1⟩ := witness n p
  obtain ⟨s, hs, h2⟩ := witness n q
  let N := 2 * Nat.log H n + 5
  have left : P^N ∣ peak n p := by
    rw [← hpP, ← pow_mul]
    apply forced hp _ hh'.1
    rw [pow_mul, hpP]
    exact (Nat.pow_le_pow_left hpr _).trans (Nat.le_mul_of_pos_right _ hp)
  have right : Q^N ∣ peak n q := by
    rw [← hqQ, ← pow_mul]
    apply forced hq _ hh'.2
    rw [pow_mul, hqQ]
    exact (Nat.pow_le_pow_left hqr _).trans (Nat.le_mul_of_pos_right _ hq)
  exact Pade.not_both ha hb hpa hqb hH hB hcost hh hN (by omega : 0 < n-s)
    (Nat.sub_le n s) (by omega : n-r ≤ n-s+33) (by omega) (left.trans h1) (right.trans h2)

private theorem power_bound {H R n e : ℕ} (hn : 0 < n) (h : R^2000 ≤ H^e) :
    threshold H R n ^ 1000 ≤ (R^5)^1000 * n^e := by
  unfold threshold
  rw [pow_add, Nat.mul_comm (R ^ _), mul_pow]
  apply Nat.mul_le_mul_left
  calc
    _ = (R^2000)^(Nat.log H n) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ (H^e)^(Nat.log H n) := Nat.pow_le_pow_left h _
    _ = (H^(Nat.log H n))^e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_log_le_self H hn.ne') _

set_option exponentiation.threshold 10000 in
private theorem triple_cost {n : ℕ} (hn : 2^8192 ≤ n) :
    (4096 * (threshold 621 17 n * threshold 508251 243 n * threshold 4287 49 n))^3 ≤
      n^8 := by
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
  have h1 := power_bound hp (by decide +kernel : 17^2000 ≤ 621^882)
  have h2 := power_bound hp (by decide +kernel : 243^2000 ≤ 508251^837)
  have h3 := power_bound hp (by decide +kernel : 49^2000 ≤ 4287^931)
  let t := threshold 621 17 n * threshold 508251 243 n * threshold 4287 49 n
  have cost : (4096*t)^1000 ≤ (2^102)^1000 * n^2650 := by
    have hc : 4096 * (17^5 * 243^5 * 49^5) ≤ 2^102 := by decide +kernel
    calc
      _ = 4096^1000 * ((threshold 621 17 n)^1000 * (threshold 508251 243 n)^1000 *
          (threshold 4287 49 n)^1000) := by unfold t; rw [mul_pow, mul_pow, mul_pow]
      _ ≤ _ := Nat.mul_le_mul_left (4096^1000) (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3)
      _ = (4096 * (17^5 * 243^5 * 49^5))^1000 * n^2650 := by
        rw [mul_pow, mul_pow, mul_pow, show 2650 = 882+837+931 by decide,
          pow_add n, pow_add n]
        ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)
  apply (Nat.pow_le_pow_iff_left (by decide : (1000 : ℕ) ≠ 0)).mp
  calc
    _ = ((4096*t)^1000)^3 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 3 1000]
    _ ≤ _ := Nat.pow_le_pow_left cost 3
    _ = 2 ^ (102 * 1000 * 3) * n^(2650*3) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    _ ≤ n^50 * n^(2650*3) := by
      apply Nat.mul_le_mul_right
      calc
        _ ≤ 2 ^ (8192 * 50) := Nat.pow_le_pow_right (by decide) (by decide)
        _ = (2^8192)^50 := pow_mul _ _ _
        _ ≤ _ := Nat.pow_le_pow_left hn _
    _ = _ := by rw [← pow_add, ← pow_mul]

set_option exponentiation.threshold 10000 in
theorem tail {n i : ℕ} (hi : 27 ≤ i) (hn : 2^8192 ≤ n) :
    (4096 * total n i)^3 ≤ n ^ (3*(indices i).card - 1) := by
  have hn0 : 508251 ≤ n := le_trans (by decide +kernel) hn
  have hx : 34 ≤ n := by omega
  let F := threshold 621 17 n
  let G := threshold 508251 243 n
  let J := threshold 4287 49 n
  have h1 : limited n (17,2,F) := by
    apply limit (A := 17) (B := 16) (a := 1) (b := 4) (P := 17) (Q := 16) hx <;>
      first | decide | omega
  have h2 : limited n (3,11,G) := by
    apply limit (A := 243) (B := 242) (a := 5) (b := 2) (P := 243) (Q := 121) hx <;>
      first | decide | omega
  have h3 : limited n (5,7,J) := by
    apply limit (A := 50) (B := 49) (a := 2) (b := 2) (P := 25) (Q := 49) hx <;>
      first | decide | omega
  let L : List Pair := [(17,2,F), (3,11,G), (5,7,J)]
  have hd : (entries L).Nodup := by
    change [17, 2, 3, 11, 5, 7].Nodup
    decide
  have hb : ∀ p ∈ entries L, p ∈ indices i := by
    have hs : ∀ p ∈ [17, 2, 3, 11, 5, 7], p < 27 ∧ p.Prime := by decide +kernel
    intro p hp
    have hm := hs p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm.2⟩
  have hw : ∀ x ∈ L, limited n x := by
    simp only [L, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨h1, h2, h3⟩
  have hp : total n i ≤ F * G * J * n ^ ((indices i).card - 3) := by
    have h := pair_product hx L hd hb hw
    simpa only [L, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, one_mul, mul_one, Nat.mul_assoc] using h
  have hcard : 3 ≤ (indices i).card := by
    have hsub : indices 27 ⊆ indices i := Finset.filter_subset_filter _ (Finset.range_mono hi)
    exact le_trans (by decide +kernel) (Finset.card_le_card hsub)
  calc
    _ ≤ (4096 * (F * G * J * n ^ ((indices i).card - 3)))^3 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hp) _
    _ = (4096 * (F * G * J))^3 * n ^ (((indices i).card-3)*3) := by
      rw [← Nat.mul_assoc 4096, mul_pow, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (triple_cost hn)
    _ = _ := by rw [← pow_add]; congr 1; omega

end Erdos699.Peaks
