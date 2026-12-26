module

public import Erdos699.CubicRational
public import Erdos699.CubicGroups
public import Erdos699.CubicLarge
public import Erdos699.CubicCover
public import Erdos699.CubicDifference
public import Erdos699.SquareCofactor
public import Erdos699.SquareNeighbors
public import Erdos699.Critical
public import Erdos699.SharpColumns
public import Erdos699.CubicForm
public import Erdos699.CubicSquarePair
public import Erdos699.CubicCoverConvergent
public import Erdos699.CubicExclusion
public import Erdos699.CubicOddSharp
public import Erdos699.CubicThreeCurve
public import Erdos699.CubicThreeSlope
public import Erdos699.CubicSlope
public import Erdos699.CubicFifths
public import Erdos699.TenColumn
public import Erdos699.SixPositionCaps
public import Erdos699.CubicLabelGCD
public import Erdos699.CubicShiftedBound
public import Erdos699.CubicOrderBoundary
public import Erdos699.CubicRowResidue
public import Erdos699.CubicHessianFloor
public import Erdos699.CubicMarkedFamilies
public import Erdos699.CubicSixthRoot
public import Erdos699.CubicSixthResidue
public import Erdos699.CubicSixthContent
public import Erdos699.CubicShiftedResidue
public import Erdos699.CubicDiscriminantGCD
public import Erdos699.CubicSquareMiddle
public import Erdos699.CubicMiddleGCD
public import Erdos699.CubicCommonPower
public import Erdos699.CubicFourthRemainder
public import Erdos699.CubicDyadicSquare
public import Erdos699.CubicHessianOnePrime
public import Erdos699.CubicHessianOddClass
public import Erdos699.CubicHessianResidue
public import Erdos699.CubicSlopeGCD
public import Erdos699.CubicSlopeConics
public import Erdos699.RowPowers
public import Erdos699.RowHigh
public import Erdos699.RowSixPowers
public import Erdos699.SevenClosure
public import Erdos699.FourteenClosure
public import Erdos699.RowEightPowers
public import Erdos699.NineClosure
public import Erdos699.EdgePowers
public import Erdos699.CubicStrongBound
public import Erdos699.CubicFrontier
public import Erdos699.CubicConductor
public import Erdos699.SlotColumns
public import Erdos699.CubicEvenSlope
public import Erdos699.AsymColumns
public import Erdos699.Column29
public import Erdos699.Middle
public import Erdos699.Rational
public import Erdos699.Third
public import Erdos699.Growth
public import Erdos699.Finite
public import Erdos699.Small

/-!
# What remains of the original statement

The unrestricted proposition is in Target. The theorem reduction_le_eight gives
the two-way reduction after column nine. The previous interface is retained.
-/

@[expose] public section
namespace Erdos699

/-- These necessary conditions impose no upper cutoff on the row. -/
def CubicRestrictions (n j : ℕ) : Prop :=
  2 ^ 54 ∣ n ∧ 10 ^ 20 < n ∧ 2 * j < n ∧ n ^ 4 < 192 * j ^ 5 ∧ n ^ 5 < 2500 * (n - 2 * j) ^ 6 ∧
  3 ≤ ((n - 2) / 2).primeFactors.card ∧
  41 ≤ ((n-2)/2).gcd (j-1) ∧
  (let B := ((n-2)/2).gcd (j-1)
   let D := n.gcd (j^2-1)
   4*D*B^2 < 3*n ∧ (¬3 ∣ n-1 → 4*D*B^2 < n)) ∧
  (let D := n.gcd (j^2-1)
   80*D^3 < 243*n ∧ (¬3 ∣ n-1 → 16*D^3 < 3*n)) ∧
  (let B := ((n-2)/2).gcd (j-1)
   ∃ L K Y V, Erdos699I3.Shifted.Data n j B L K Y V ∧
     ∀ a b : ℕ, 0 < a → 0 < b → V*b^3 ≠ Y*a^3) ∧
  (∀ t u : ℕ, 2^t ∣ j → u ∣ n → Odd u → 80*(2^t)^6*u^3 < 81*n) ∧
  (∀ s : ℕ, 2^s ∣ (j-1)*(n-j-1) → 2*2^s < 9*((n-2)/2).gcd (j-1) ∧
    16*(2^s)^3 < 243*n) ∧
  (let m := n/2
   let R := 9*j^4 % (2*n)
   (9*j^4+9*m*j^2*(j-1)*(5*j+1)) % (m^2) = R ∧
     0 < R ∧ 8*R < 9*n ∧ (n.gcd j)^3 ∣ R ∧ 18*(j*(n-j))^2 < n*(n-1)^2*R) ∧
  (let R := (9*j^4) % (2*n)
   let G := n.gcd j
   8*R < 9*n ∧ 9*(j*(n-j)) < 2*n*R ∧ n*R < 9*(j*(n-j)) ∧ G^3 ∣ R ∧
     (2 ≤ G → (18*j^4) % (n*G^2) = 2*R) ∧
     (n-1)^2*R*(n-2)+18*(j*(n-j))^2 = 9*n*(n-1)*(j*(n-j))) ∧
  (let M := (n-2)/2
   let B := M.gcd (j-1)
   let G := n.gcd j
   ∃ A r : ℕ, 0<A ∧ 0<r ∧ M=A*B ∧
     3*(j*(n-j))=(n-1)*(G^2*r)*A ∧ 3 ≤ G^2*r ∧ 2*(G^2*r)<3*B ∧
     (IsSquare n → (B%8=1 ∨ B%8=7) ∧ (r%8=3 ∨ r%8=5))) ∧
  (∀ B p a : ℕ, B = ((n-2)/2).gcd (j-1) → p.Prime → p^a ∣ B →
    2*B*(j*(n-j))=(n-1)*(n-2) → (p^a)^5 < n+4*B^4) ∧
  (∀ B p a : ℕ, B = ((n-2)/2).gcd (j-1) → p.Prime → B = p^a →
    2*B*(j*(n-j))=(n-1)*(n-2) → B^7 < n) ∧
  (∃ (a d e : ℕ) (f : Erdos699I3.Hessian.Binary),
    (d=1 ∨ d=3) ∧ n=n.gcd j*d*2^a ∧ 36 ≤ a ∧ f.disc=e ∧ f.Nonzero ∧ Odd f.c ∧
    f.d = -(2^a:ℤ) ∧ Erdos699I3.Hessian.Witness e ∧ 1509 ≤ e ∧
    Erdos699I3.Hessian.DyadicLower e ∧ Erdos699I3.Hessian.OddFloor e ∧
    Erdos699I3.Hessian.ByParity (n.gcd j) e ∧
    (∀ k r : ℕ, e ≠ 229*4^k*5^r) ∧
    (∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ e) ∧
    Erdos699I3.Hessian.AvoidsFamilies e ∧
    16*e*(n.gcd j*d)^4 < 27*n ∧ 24144*(n.gcd j*d)^4 < 27*n ∧ 24144*(n.gcd j)^4 < 27*n ∧
    ∀ u : ℕ, u ∣ n → Odd u → 24144*u^4 < 27*n) ∧
  (∃ a : ℕ, 53 ≤ a ∧ 2^a ∣ n ∧ 2^a ∣ Nat.gcd (n.choose 3) (n.choose j) ∧
    24144*n^3 < 27*(2^a)^4 ∧
    ∀ t : ℕ, 2^t ∣ j → 80*(2^t)^3*n^2 < 81*(2^a)^3 ∧
      t+45 ≤ a ∧ 2^(t+53) ∣ n ∧ 2^(2*t+45) ∣ n) ∧
  Erdos699I3.thirdCurve n j ≠ 0 ∧
  (∃ N X C q : ℕ, n = n.gcd j*N ∧ N ∣ 3*2^n.factorization 2 ∧
    Odd X ∧ Erdos699I3.Cover.Data (n.gcd j) N X C q ∧ 3 ∣ q ∧
    16*C*(n.gcd j)^4 < 27*n ∧ 77 ≤ C ∧ (Odd (n.gcd j) → 392 ≤ C) ∧
    (∀ u : ℕ, u ∣ n → Odd u → 392*u^4 ≤ C*(n.gcd j)^4) ∧
    (∀ e w : ℕ, C = e*w^2 → X.Coprime w →
      Erdos699I3.Lattice.Witness e ∧ Erdos699I3.Lattice.test e = true) ∧
    (¬3 ∣ X → ∀ e w : ℕ, C = e*w^2 → X.Coprime w → Erdos699I3.Lattice.StrongWitness e) ∧
    (3 ∣ N → ∀ e w : ℕ, C = 81*e*w^2 → X.Coprime w → Erdos699I3.Lattice.StrongWitness e)) ∧
  (∀ H u : ℕ, n = H*u → Odd u →
    ∃ F W y : ℕ, 0 < F ∧ 0 < W ∧ 0 < y ∧ 128*F*u^3 < 27*H ∧
      W^3 = 54*F*H^2+y^2 ∧ y*u < 3*W) ∧
  (2 ^ 307 ≤ n → n ^ 9 < 2 ^ 67 * Nat.dist (3*j) n ^ 11) ∧
  (∀ q a : ℕ, 1 ≤ q → 2 * a ≤ q → 2 ^ 212 * q ^ 60 ≤ n →
    n ^ 4 < 2 ^ 64 * q * Nat.dist (q * j) (a * n) ^ 5) ∧
  (∀ q a : ℕ, 1 ≤ q → 2 * a ≤ q → 2 ^ 212 * q ^ 60 ≤ n →
    n ^ 9 < 2 ^ 67 * q * Nat.dist (q * j) (a * n) ^ 11) ∧
  (∀ p k : ℕ, p.Prime → p ≠ 2 → p ∣ n.choose 3 → 1 ≤ n / p^k →
    2^212 * (n / p^k)^60 ≤ n →
    n^9 < 2^67 * (n / p^k) * ((n / p^k) * (n % p^k))^11) ∧
  (∀ q a : ℕ, Even q → Odd a → 2 * a ≤ q → 2 ^ 151 * q ^ 60 ≤ n →
    n ^ 9 < 2 ^ 53 * q * Nat.dist (q * j) (a * n) ^ 11) ∧
  (∀ u p k : ℕ, u ∣ n → Odd u → p.Prime → p ^ k ∣ n - 1 →
    27 * u ^ 2 * (p ^ k) ^ 6 < 4 * n ^ 4) ∧
  (∀ p k : ℕ, p.Prime → p ^ k ∣ (n - 2) / 2 → (p ^ k) ^ 2 < 2 * n) ∧
  (∀ X H δ : ℕ, δ = 1 ∨ δ = 2 → n = δ * X ^ 2 → H = X - 1 ∨ H = X + 1 →
    ∀ r : ℕ, r ≤ δ → ¬ H ∣ j - r) ∧
  (∀ X D Q : ℕ, n = X ^ 2 → D * Q = X - 1 ∨ D * Q = X + 1 →
    Q ∣ j ∨ Q ∣ n - j → X < 2 ^ 19 * D ^ 12) ∧
  (∀ q a : ℕ, 1 ≤ q →
    let r := Nat.dist (q * j) (a * n)
    n.gcd (q*j) * n ^ 2 < 3 * r * max (r ^ 2) (n * q ^ 2) + 3 * n * q ^ 3) ∧
  (∀ D z : ℕ, D ∣ n → D^3 ≤ 27648*(Nat.dist j (z*D)+2)^6*n) ∧
  (∀ q a : ℕ, 1 ≤ q → 2 * a ≤ q → 2 ^ 18 * q ^ 6 ≤ n →
    n ^ 2 < 8 * Nat.dist (q * j) (a * n) ^ 3)

/-- Necessary conditions in the cubic case, with the same prime threshold as the question. -/
theorem cubic_constraints {n j : ℕ} (hj : 3 < j) (hjn : j ≤ n / 2)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    CubicRestrictions n j := by
  have h : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2 := by
    intro p hp hd
    have := hp.two_le
    by_contra hne
    exact hbad ⟨p, hp, by omega, hd⟩
  have hn : 2 * j ≤ n := by omega
  obtain ⟨-, h₂, _⟩ := Erdos699I3.i3_constraints hj hn h
  obtain ⟨h54, h20⟩ := Erdos699I3.i3_frontier hj hn h
  exact ⟨h54, h20, h₂, Erdos699I3.i3_edge hj hn h,
    Erdos699I3.i3_center hj hn h, Erdos699I3.i3_three_primes hj hn h,
    Erdos699I3.i3_middle_forty_one hj hn h,
    Erdos699I3.i3_middle_gcd hj hn h,
    Erdos699I3.i3_shifted_bound hj hn h,
    Erdos699I3.i3_shifted_profile hj hn h,
    fun _ u ht hu ho => ((Erdos699I3.i3_column_boundary hj hn h ht).2.2.2 u hu ho).1,
    fun _ hs => ⟨(Erdos699I3.i3_shift_order hj hn h hs).1, (Erdos699I3.i3_shift_order hj hn h hs).2.1⟩,
    Erdos699I3.i3_row_residue hj hn h,
    Erdos699I3.i3_fourth_remainder hj hn h,
    Erdos699I3.i3_middle_scale hj hn h,
    fun _ _ _ => Erdos699I3.i3_middle_fifth hj hn h,
    fun _ _ _ => Erdos699I3.i3_middle_seventh hj hn h,
    Erdos699I3.i3_hessian_floor hj hn h,
    Erdos699I3.i3_common_power hj hn h,
    Erdos699I3.i3_not_third_curve hj hn h,
    Erdos699I3.i3_strong_profile hj hn h,
    fun _ _ => Erdos699I3.i3_scaled_mordell hj hn h,
    Erdos699I3.i3_third_slope hj hn h,
    fun _ _ => Erdos699I3.i3_slope_four_fifths hj hn h,
    fun _ _ => Erdos699I3.i3_slope_nine_elevenths hj hn h,
    fun _ _ => Erdos699I3.i3_digit_nine_elevenths hj hn h,
    fun _ _ => Erdos699I3.i3_even_slope hj hn h,
    fun _ _ _ => Erdos699I3.i3_first_power hj hn h,
    fun _ _ hp hd => (Erdos699I3.i3_second_power hj hn h (one_dvd n) odd_one hp hd).1,
    fun _ _ _ => Erdos699I3.i3_square_labels hj hn h,
    fun _ _ _ => Erdos699I3.i3_square_group hj hn h,
    (fun _ a hq => Erdos699I3.i3_all_slopes_gcd hj hn h hq a),
    fun _ z hd => Erdos699I3.i3_divisor_cubic hj hn h hd z,
    fun _ _ => Erdos699I3.i3_rational_bound hj hn h⟩

/-- The original conclusion for 10 ≤ i ≤ 13 and every i ≥ 15. -/
theorem covered_columns {n i j : ℕ} (hi : (10 ≤ i ∧ i ≤ 13) ∨ 15 ≤ i) (hij : i < j)
    (hj : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_cases hten : i = 10
  · subst i
    exact ten_column hij hj
  by_cases hslot : i = 12 ∨ i = 15
  · exact slot_columns hslot hij hj
  by_cases hasym : i ≤ 25
  · exact asym_columns (by omega) hij hj
  by_cases hil : 35 ≤ i
  · exact E699Whole.unbounded_columns n i j hil hij hj
  by_cases hcrit : i = 28 ∨ i = 31 ∨ i = 34
  · exact critical_columns hcrit hij hj
  by_cases hpade : i = 27 ∨ i = 30 ∨ i = 33
  · exact pade_columns hpade hij hj
  by_cases h29 : i = 29
  · subst i
    exact column_29 hij hj
  exact sharp_columns (by omega) hij hj

/-- Every column from ten onwards, with no upper bound on the row. -/
theorem columns_ge_ten {n i j : ℕ} (hi : 10 ≤ i) (hij : i < j) (hj : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_cases h : i = 14
  · subst i
    exact column_fourteen hij hj
  exact covered_columns (by omega) hij hj

/-- Each failure needs a repeated prime strictly below the required threshold,
and one can always choose such a prime at most 13. -/
theorem small_square_of_failure {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    ∃ p : ℕ, p.Prime ∧ p < i ∧ p ≤ 13 ∧ p^2 ∣ n ∧ (7 < p → p^46 ∣ n) := by
  have hlow : 3 ≤ i := by
    by_contra! h
    exact hbad (of_le_two hi hij hj (by omega))
  have hcols : i ≤ 9 := by
    by_contra! h
    exact hbad (columns_ge_ten h hij hj)
  by_cases h9 : i = 9
  · subst i
    obtain ⟨p,hp,hl,hd⟩ := Row.nine hij hj hbad
    exact ⟨p,hp,hl,by omega,(pow_dvd_pow p (by decide : 2 ≤ 133)).trans hd,
      fun _ => (pow_dvd_pow p (by decide : 46 ≤ 133)).trans hd⟩
  suffices 4 ∣ n ∨ (3 < i ∧ 9 ∣ n) ∨ (5 < i ∧ 25 ∣ n) ∨ (7 < i ∧ 49 ∣ n) by
    rcases this with h|⟨hl,h⟩|⟨hl,h⟩|⟨hl,h⟩
    · exact ⟨2,by decide,hlow,by decide,h,by omega⟩
    · exact ⟨3,by decide,hl,by decide,h,by omega⟩
    · exact ⟨5,by decide,hl,by decide,h,by omega⟩
    · exact ⟨7,by decide,hl,by decide,h,by omega⟩
  rcases (show i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ((pow_dvd_pow 2 (by decide : 2 ≤ 54)).trans (cubic_constraints hij hj hbad).1)
  · have := Row.four hij hj hbad
    omega
  · have := Row.five hij hj hbad
    omega
  · have := Row.six hij hj hbad
    omega
  · have := Row.seven hij hj hbad
    omega
  · have := Row.eight hij hj hbad
    omega

/-- The exact original conclusion, in every column of every squarefree row. -/
theorem squarefree_rows {n i j : ℕ} (hn : Squarefree n) (hi : 1 ≤ i)
    (hij : i < j) (hj : j ≤ n/2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain ⟨p,hp,-,-,hd,-⟩ := small_square_of_failure hi hij hj hbad
  exact Nat.squarefree_iff_prime_squarefree.mp hn p hp (by simpa [sq] using hd)

/-- The earlier reduction, before the exclusion of the ninth column.
All auxiliary constraints in the reverse direction are proved above. -/
theorem reduction :
    Statement ↔
      ∀ n i j : ℕ, 3 ≤ i → (i ≤ 9 ∧ i ≠ 7) →
        12 * i < j → j + 1 < n / 2 → n ≤ j ^ 2 →
        (3 * j + 2 < n ∨ n + i + 1 < 3 * j) →
        (i = 9 → NineRestrictions n ∧ NineLocations n) →
        (2^1024 ≤ n → (i = 4 → n^14 < j^25) ∧ (i = 5 → n^37 < j^50) ∧
          (i = 6 → n^5 < j^8) ∧ (i = 8 → n^2 < j^3) ∧
          (i = 9 → n^4 < j^5)) →
        (∀ a q : ℕ, 2 ≤ q → a ≤ q → a.Coprime q →
          n - i < i.factorial * (Nat.dist (q * j) (a * n) + q * i) ^ Rational.width i) →
        n.choose (i / 2) ≤ n ^ (2 * i.primeCounting) →
        (n - i) ^ (i / 2) ≤ Middle.diagonal i * n ^ (Middle.small i).card *
          Middle.window i (n - 2 * j) * (i / 2 - 1).factorial →
        (i = 3 → CubicRestrictions n j) →
        (i = 4 → 32 ∣ n ∨ 81 ∣ n) →
        (i = 5 → 16 ∣ n ∨ 27 ∣ n) →
        (i = 6 → 8 ∣ n ∨ 27 ∣ n ∨ 25 ∣ n) →
        (i = 8 → 4 ∣ n ∨ 9 ∣ n ∨ 25 ∣ n ∨ 49 ∣ n) →
        (i = 9 → ∃ p : ℕ, p.Prime ∧ p < 9 ∧ p^133 ∣ n) →
        (4 ≤ i → i ≤ 5 → 2 ^ 30 ≤ n → 6 ∣ Nat.gcd (n.choose i) (n.choose j)) →
        ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  constructor
  · intro h n i j hi _ hj' hj _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact h n i j (by omega) (by omega) (by omega)
  intro h n i j hi hij hj
  by_cases hi2 : i ≤ 2
  · exact of_le_two hi hij hj hi2
  by_cases hhigh : 10 ≤ i
  · exact columns_ge_ten hhigh hij hj
  by_cases hseven : i = 7
  · subst i
    exact Seven.column_seven hij hj
  by_cases hj' : j ≤ 12 * i
  · exact E699H1.twelve_mul n i j hi hij hj hj'
  by_cases hm : n / 2 ≤ j + 1
  · exact near_middle hi hij hj hm
  by_cases ht : n ≤ 3 * j + 2 ∧ 3 * j ≤ n + i + 1
  · exact near_third hi hij hj ht.1 ht.2
  by_contra hbad
  refine hbad (h n i j (by omega) (by omega)
    (by omega) (by omega) ?_ (by omega) ?_
    (fun hn =>
      let e := edge_powers hij hj hn hbad
      ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2.1⟩)
    (fun _ _ => Rational.bound (by omega) hij hj hbad)
    (split_bound hij hj (by omega) hbad) (Middle.gap (by omega) hij hj hbad) ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · exact le_of_not_gt (fun hs => hbad (of_sq_lt n i j hi hij hj hs))
  · rintro rfl
    exact ⟨nine_restrictions hij hj hbad, nine_locations hij hj hbad⟩
  · rintro rfl
    exact cubic_constraints hij hj hbad
  · rintro rfl
    exact Row.four hij hj hbad
  · rintro rfl
    exact Row.five hij hj hbad
  · rintro rfl
    exact Row.six hij hj hbad
  · rintro rfl
    exact Row.eight hij hj hbad
  · rintro rfl
    exact Row.nine hij hj hbad
  · exact fun hi4 hi5 hn => six_dvd_of_small_bad hn hi4 hi5 hij hj hbad

/-- Every column from nine onwards, with no upper bound on the row. -/
theorem columns_ge_nine {n i j : ℕ} (hi : 9 ≤ i) (hij : i < j) (hj : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_cases h : i = 9
  · subst i
    exact column_nine hij hj
  exact columns_ge_ten (by omega) hij hj

/-- A counterexample requires a repeated prime from 2, 3, 5, 7. -/
theorem small_prime_square_of_failure {n i j : ℕ} (hi : 1 ≤ i)
    (hij : i < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    ∃ p : ℕ, p.Prime ∧ p < i ∧ p ≤ 7 ∧ p^2 ∣ n := by
  have hi9 : ¬9 ≤ i := fun h => hbad (columns_ge_nine h hij hj)
  obtain ⟨p,hp,hl,_,hd,_⟩ := small_square_of_failure hi hij hj hbad
  exact ⟨p,hp,hl,by omega,hd⟩

/-- All columns are covered if none of the first four prime squares divides n. -/
theorem of_no_small_square {n i j : ℕ} (h4 : ¬4 ∣ n) (h9 : ¬9 ∣ n)
    (h25 : ¬25 ∣ n) (h49 : ¬49 ∣ n)
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n/2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain ⟨p,hp,_,hp7,hd⟩ := small_prime_square_of_failure hi hij hj hbad
  have h2 := hp.two_le
  have ho := hp.eq_two_or_odd
  rcases (show p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 by omega) with rfl|rfl|rfl|rfl
  · exact h4 hd
  · exact h9 hd
  · exact h25 hd
  · exact h49 hd

/-- The remaining indices are 3, 4, 5, 6 and 8. The earlier reduction
is retained for applications that use its auxiliary conditions at nine. -/
theorem reduction_le_eight :
    Statement ↔
      ∀ n i j : ℕ, 3 ≤ i → (i ≤ 8 ∧ i ≠ 7) →
        12 * i < j → j + 1 < n / 2 → n ≤ j ^ 2 →
        (3 * j + 2 < n ∨ n + i + 1 < 3 * j) →
        (2^1024 ≤ n → (i = 4 → n^14 < j^25) ∧ (i = 5 → n^37 < j^50) ∧
          (i = 6 → n^5 < j^8) ∧ (i = 8 → n^2 < j^3)) →
        (∀ a q : ℕ, 2 ≤ q → a ≤ q → a.Coprime q →
          n - i < i.factorial * (Nat.dist (q * j) (a * n) + q * i) ^ Rational.width i) →
        n.choose (i / 2) ≤ n ^ (2 * i.primeCounting) →
        (n - i) ^ (i / 2) ≤ Middle.diagonal i * n ^ (Middle.small i).card *
          Middle.window i (n - 2 * j) * (i / 2 - 1).factorial →
        (i = 3 → CubicRestrictions n j) →
        (i = 4 → 32 ∣ n ∨ 81 ∣ n) →
        (i = 5 → 16 ∣ n ∨ 27 ∣ n) →
        (i = 6 → 8 ∣ n ∨ 27 ∣ n ∨ 25 ∣ n) →
        (i = 8 → 4 ∣ n ∨ 9 ∣ n ∨ 25 ∣ n ∨ 49 ∣ n) →
        (4 ≤ i → i ≤ 5 → 2 ^ 30 ≤ n → 6 ∣ Nat.gcd (n.choose i) (n.choose j)) →
        ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  constructor
  · intro h n i j hi _ hj' hj
    intros
    exact h n i j (by omega) (by omega) (by omega)
  intro h
  apply reduction.mpr
  intro n i j hi hcols hij hj hsq ht _ hedge hr hb hm hc h4 h5 h6 h8 _ hd
  by_cases h9 : i = 9
  · subst i
    exact column_nine (by omega) (by omega)
  refine h n i j hi ⟨by omega,hcols.2⟩ hij hj hsq ht ?_ hr hb hm hc h4 h5 h6 h8 hd
  intro hn
  obtain ⟨e4,e5,e6,e8,_⟩ := hedge hn
  exact ⟨e4,e5,e6,e8⟩

end Erdos699
