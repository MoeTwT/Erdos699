module

public import Erdos699.EightPascalSeed5102
public import Erdos699.EightColumnHigh5102
import all Erdos699.EightPascalLoss5102

/-! # Exact multiplier for the four residual powers in placement 5102

The only possible costs are one binary level and one level at seven.
Both are detected by j modulo 56. The same bound for the shared powers
also controls the gcd remaining on the bottom normalized Pascal row.
-/

@[expose] public section
namespace Erdos699.PascalBlock
open Finset Peaks Peaks.Slots Peaks.Eight Peaks.Eight.Residual

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

def carryFactor (j : ℕ) := (if j%8 ≤ 5 then 1 else 2) * (if j%7 ≤ 2 then 1 else 7)

theorem residualMass_four (n j : ℕ) : residualMass n j = four n j := by
  rw [residualMass, show indices 8 = {2,3,5,7} by decide +kernel]
  simp [four, Nat.mul_assoc]

private theorem shared_test {n j p e : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hp : p ∈ indices 8) (hd : p^e ∣ n-slot n p) :
    p^e ∣ sharedMass n j ↔ j % p^e ≤ slot n p := by
  have ht := slot_lt n p
  have hs : 0 < sharedMass n j :=
    prod_pos fun _ h => pow_pos (mem_filter.mp h).2.pos _
  rw [(mem_filter.mp hp).2.pow_dvd_iff_le_factorization hs.ne']
  unfold sharedMass sharedPower
  rw [E699Whole.prime_product_factorization (indices 8) (fun _ h => (mem_filter.mp h).2)
    (fun q => shared n j (slot n q) q) p, ite_eq_left hp,
    shared_iff (mem_filter.mp hp).2 (by omega) (by omega), and_iff_right hd]

private theorem reduce56 (x : ℕ) (hx : 4 ∣ x) :
    Nat.gcd 56 x * ((if 8 ∣ x then 1 else 2) * (if 7 ∣ x then 1 else 7)) = 56 := by
  have h : ∀ r ∈ range 56, 4 ∣ r →
      Nat.gcd 56 r * ((if 8 ∣ r then 1 else 2) * (if 7 ∣ r then 1 else 7)) = 56 := by
    decide +kernel
  rw [Nat.gcd_rec 56 x, Nat.gcd_comm]
  simp only [show 8 ∣ x ↔ 8 ∣ x%56 by omega,
    show 7 ∣ x ↔ 7 ∣ x%56 by omega]
  exact h _ (mem_range.mpr (Nat.mod_lt x (by decide))) (by omega)

private theorem scale_power {a b n r s u v : ℕ} (hb : 0 < b) (ha : a ≤ b^r)
    (hn : b^s ≤ n) (he : r*u ≤ s*v) : a^u ≤ n^v := by
  apply (Nat.pow_le_pow_left ha u).trans
  apply le_trans _ (Nat.pow_le_pow_left hn v)
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right hb he

private theorem scaled_bound {a b c n z : ℕ} (hn : 0 < n)
    (hb : 0 < b) (ha : a ≤ b^10) (hbig : b^100000000 ≤ n) (hd : z ≤ a*c)
    (hs : c^33000000 < n^2750272) : z^1000000 < n^83342 := by
  have hc : a^33000000 ≤ n^14 := scale_power hb ha hbig (by decide)
  apply (Nat.pow_lt_pow_iff_left (by decide : 33 ≠ 0)).mp
  rw [← pow_mul, ← pow_mul]
  apply (Nat.pow_le_pow_left hd _).trans_lt
  rw [mul_pow]
  apply (Nat.mul_le_mul_right _ hc).trans_lt
  apply (Nat.mul_lt_mul_of_pos_left hs (pow_pos hn 14)).trans_le
  rw [← pow_add]

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)

include hij hj hbad hr

theorem shared_carry5102 :
    Nat.gcd 56 (sharedMass n j) * carryFactor j = 56 := by
  have hs := (slot_pack hij hj hbad).trans hr
  have s2 : slot n 2 = 5 := congrArg (fun q => q.a) hs
  have s7 : slot n 7 = 2 := congrArg (fun q => q.d) hs
  have h2 : n%8 = 5 := congrArg (fun q => q.a) hr
  have h7 : n%343 = 2 := congrArg (fun q => q.d) hr
  have hp2 : 2 ∈ indices 8 := by decide +kernel
  have hp7 : 7 ∈ indices 8 := by decide +kernel
  have h4 : 4 ∣ sharedMass n j :=
    (shared_test (e:=2) hij hj hp2 (by omega)).mpr (by omega)
  have ha : 8 ∣ sharedMass n j ↔ j%8 ≤ 5 := by
    rw [← s2]
    exact shared_test (e:=3) hij hj hp2 (by omega)
  have hb : 7 ∣ sharedMass n j ↔ j%7 ≤ 2 := by
    rw [← s7]
    exact shared_test (e:=1) hij hj hp7 (by omega)
  have hc := reduce56 _ h4
  simp only [ha,hb] at hc
  exact hc

theorem four_content5102 :
    four n j = carryFactor j * Nat.gcd (four n j) (Nat.gcd (n.choose 8) (n.choose j)) := by
  have hd := four_dvd_choose (by omega : 8 ≤ n) (by omega : j ≤ n)
  have hm := residualMass_mul (by omega : 8 ≤ n) j
  rw [residualMass_four] at hm
  have he : 56 * Nat.gcd (four n j) (Nat.gcd (n.choose 8) (n.choose j)) =
      four n j * Nat.gcd 56 (sharedMass n j) := by
    rw [← Nat.gcd_mul_left, binomial_gcd5102 hij hj hbad hr, ← Nat.gcd_assoc,
      Nat.gcd_eq_left (Nat.mul_dvd_mul_left 56 hd), ← hm, Nat.mul_comm 56 (four n j),
      Nat.gcd_mul_left]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 56)
  calc
    _ = (Nat.gcd 56 (sharedMass n j) * carryFactor j) * four n j := by
      rw [shared_carry5102 hij hj hbad hr]
    _ = carryFactor j * (four n j * Nat.gcd 56 (sharedMass n j)) := by ring
    _ = _ := by rw [← he]; ring

/-- The multiplier is necessary as well as sufficient. -/
theorem four_scaled_iff5102 (z : ℕ) :
    four n j ∣ z * Nat.gcd (n.choose 8) (n.choose j) ↔ carryFactor j ∣ z := by
  let G := Nat.gcd (n.choose 8) (n.choose j)
  have he := four_content5102 hij hj hbad hr
  have hp : 0 < Nat.gcd (four n j) G :=
    Nat.gcd_pos_of_pos_left _ ((residualMass_four n j) ▸ residualMass_pos n j)
  constructor
  · intro hd
    have hh : four n j ∣ z * Nat.gcd (four n j) G := by
      rw [← Nat.gcd_mul_left]
      exact Nat.dvd_gcd (dvd_mul_left _ _) hd
    apply (Nat.mul_dvd_mul_iff_right hp).mp
    change carryFactor j * Nat.gcd (four n j) (Nat.gcd (n.choose 8) (n.choose j)) ∣ _
    rw [← he]
    exact hh
  intro hz
  rw [he]
  exact Nat.mul_dvd_mul hz (Nat.gcd_dvd_right _ _)

theorem four_dvd_fourteen5102 :
    four n j ∣ 14 * Nat.gcd (n.choose 8) (n.choose j) := by
  rw [four_scaled_iff5102 hij hj hbad hr]
  unfold carryFactor
  split <;> split <;> decide

theorem last_content_bound5102 :
    (rowGcd n 8 j 8 * binaryLoss j)^1000000 < n^83342 := by
  have hn : 0 < n := by omega
  have h := joint_high5102 hij hj hbad hr
  have hmw : sharedMass n j ^ 33 ≤ sharedWeight n j :=
    mass_to_weight (by rw [slot_pack hij hj hbad]; exact Or.inr (Or.inl hr))
  have hs : sharedMass n j ^ 33000000 < n^2750272 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=n^171249728)
    calc
      _ ≤ n^171249728 * sharedWeight n j ^ 1000000 := by
        have hh := Nat.pow_le_pow_left hmw 1000000
        rw [← pow_mul] at hh
        exact Nat.mul_le_mul_left _ hh
      _ < (j*(n-j))^87000000 := h
      _ ≤ (n*n)^87000000 := Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) (Nat.sub_le _ _)) _
      _ = _ := by rw [mul_pow, ← pow_add, ← pow_add]
  have hpos : 0 < sharedMass n j := prod_pos fun _ hp => pow_pos (mem_filter.mp hp).2.pos _
  have hd := Nat.le_of_dvd (Nat.mul_pos (by decide) hpos) (last_content5102 hij hj hbad hr)
  exact scaled_bound hn (by decide : 0 < 2) (by decide : 720 ≤ 2^10)
    (large hij hj hbad) hd hs

end Erdos699.PascalBlock
