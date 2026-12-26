import Erdos699
import Lean

open Lean Elab Command

-- Compare against the original type independently of how Statement is defined.
example : Erdos699.Statement =
    (∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n / 2 →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j)) := rfl

-- Check the unrestricted seventh column independently of the general reduction.
example : ∀ n j : ℕ, 7 < j → j ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (Nat.choose n 7) (Nat.choose n j) :=
  @Erdos699.Seven.column_seven

#print axioms Erdos699.Seven.column_seven

-- The ninth column is still open above the cutoff. Check both parts separately.
set_option exponentiation.threshold 1000000000 in
example : ∀ n j : ℕ, 9 < j → j ≤ n / 2 → n < 2^100000000 →
    ∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (Nat.choose n 9) (Nat.choose n j) :=
  @Erdos699.nine_initial

example : ∀ n j : ℕ, 9 < j → j ≤ n / 2 →
    (¬∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (Nat.choose n 9) (Nat.choose n j)) →
    Erdos699.NineRestrictions n :=
  @Erdos699.nine_restrictions

set_option exponentiation.threshold 1000000000 in
example : ∀ n j : ℕ, 9 < j → j ≤ n / 2 → n < 2^475000000 →
    ∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j) :=
  @Erdos699.nine_extended

set_option exponentiation.threshold 1000000000 in
example : ∀ n j : ℕ, 9 < j → j ≤ n / 2 →
    (¬∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j)) →
    ∃ q ∈ Erdos699.Peaks.Nine.Portfolio.remaining1,
      2^300000000 ∣ n ∧ 3^180000000 ∣ n-q.b ∧
      5^100000000 ∣ n-q.c ∧ 7^100000000 ∣ n-q.d :=
  @Erdos699.nine_large_divisors

#print axioms Erdos699.nine_initial
#print axioms Erdos699.Peaks.Nine.Portfolio.large_levels
#print axioms Erdos699.nine_large_height
#print axioms Erdos699.nine_large_divisors_at
#print axioms Erdos699.nine_large_divisors

set_option exponentiation.threshold 1000000000 in
example : ∀ n j : ℕ, 9 < j → j ≤ n / 2 →
    (¬∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j)) →
    2^300000000 ∣ n ∧ 5^100000000 ∣ n-1 ∧ 7^100000000 ∣ n-2 ∧ 3^180000000 ∣ n-3 :=
  @Erdos699.nine_forced_divisors

#print axioms Erdos699.nine_forced_divisors
#print axioms Erdos699.nine_location_exact
#print axioms Erdos699.nine_two_seven
#print axioms Erdos699.nine_extended
#print axioms Erdos699.nine_restrictions
#print axioms Erdos699.nine_prime_powers
#print axioms Erdos699.nine_locations
#print axioms Erdos699.nine_location_bounds
#print axioms Erdos699.nine_location_cover
#print axioms Erdos699.nine_location_unique
#print axioms Erdos699.nine_residues
#print axioms Erdos699.nine_of_residue
#print axioms Erdos699.transfer_initial_choose
#print axioms Erdos699.transfer_shift_both
#print axioms Erdos699.cubic_first_row
#print axioms Erdos699.cubic_second_row
#print axioms Erdos699.cubic_odd_factor_row
#print axioms Erdos699.quartic_prime_power_rows
#print axioms Erdos699.quartic_third_band
#print axioms Erdos699.quartic_third_distance
#print axioms Erdos699.nine_transfer_at
#print axioms Erdos699.nine_third_distance
#print axioms Erdos699.Peaks.Nine.Three.cut0_holds
#print axioms Erdos699.Peaks.Nine.Three.cut1_holds
#print axioms Erdos699.Peaks.Nine.Portfolio.mem_remaining1
#print axioms Erdos699.Peaks.Nine.P164.bound
#print axioms Erdos699.Peaks.Nine.P186.bound

example : ∀ n j : ℕ, 9 < j → j ≤ n / 2 →
    (¬∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (Nat.choose n 9) (Nat.choose n j)) →
    Erdos699.NineLocations n :=
  @Erdos699.nine_locations

example : Erdos699.Peaks.Nine.Portfolio.remaining1.length = 1 :=
  Erdos699.Peaks.Nine.Portfolio.remaining1_length

example : Erdos699.Peaks.Nine.Portfolio.remaining1.Nodup :=
  Erdos699.Peaks.Nine.Portfolio.remaining1_nodup

example : ∀ n j : ℕ, 9 < j → j ≤ n / 2 →
    n % 25200 ≠ 8976 →
    ∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j) :=
  @Erdos699.nine_of_residue

-- Check the last placement independently of the transfer proofs.
example : ∀ n j : ℕ, 9 < j → j ≤ n/2 →
    (¬∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j)) →
    (n-5 ∣ j.choose 6 ∧ (n-5)*(n-7) ∣ j.choose 8) ∧
    (n-5 ∣ (n-j).choose 6 ∧ (n-5)*(n-7) ∣ (n-j).choose 8) :=
  @Erdos699.nine_transfer_at

-- Compare with the two row thresholds in Martini, RowFamilies (v0.5.0).
example {n j c p e : ℕ} (hc : 1 ≤ c) (hp : p.Prime) (hn : n = 2*c*p^e+2)
    (hx : 48*c^2 ≤ p^e) (hj : 4 ≤ j) (hj2 : j ≤ n/2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) :=
  Erdos699.cubic_second_row hp hn (by nlinarith) hj hj2

example {n j c p e : ℕ} (hc : 1 ≤ c) (hp : p.Prime) (hn : n = c*p^e+1)
    (hx : 24*c^2-6*c+1 ≤ p^e) (hj : 4 ≤ j) (hj2 : j ≤ n/2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  have hh : 6*c ≤ 23*c^2 := by nlinarith
  exact Erdos699.cubic_first_row hp hn (by omega) hj hj2

example : ∀ n j : ℕ, 14 < j → j ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ 14 ≤ p ∧ p ∣ Nat.gcd (Nat.choose n 14) (Nat.choose n j) :=
  @Erdos699.column_fourteen

example : ∀ n i j : ℕ, 10 ≤ i → i < j → j ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) :=
  @Erdos699.columns_ge_ten

#print axioms Erdos699.column_fourteen
#print axioms Erdos699.columns_ge_ten

run_cmd do
  let env ← getEnv
  for file in ← System.FilePath.readDir "Erdos699" do
    if file.path.extension == some "lean" then
      let modName := Name.str `Erdos699 (file.fileName.dropEnd 5).toString
      if (env.getModuleIdx? modName).isNone then
        throwError "Module is missing from the root imports: {modName}"
  let mut checked : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Erdos699).isPrefixOf mod do continue
    modules := modules + 1
    for ci in data.constants do
      if ci.isAxiom then throwError "Project axiom: {ci.name}"
      unless ci.isTheorem do continue
      let axs ← Lean.collectAxioms ci.name
      for ax in axs do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{ci.name} depends on {ax}"
      checked := checked + 1
  if checked == 0 then throwError "No project theorems were audited"
  logInfo m!"Audited {checked} theorem declarations in {modules} modules."
  logInfo "ERDOS699_I7=proved"
  logInfo "ERDOS699_I9=partial"
  logInfo "ERDOS699_I14=proved"
  logInfo "ERDOS699_GE10=proved"
  if let some decl := env.find? `Erdos699.erdos_699 then
    unless decl.isTheorem do throwError "Expected a theorem for the main result"
    let exactType ← liftTermElabM do
      Meta.isDefEq decl.type (mkConst ``Erdos699.Statement)
    unless exactType do throwError "The main theorem does not match the original statement"
    logInfo "ERDOS699_STATUS=proved"
  else
    logInfo "ERDOS699_STATUS=open"
