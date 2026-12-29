module

public import Erdos699.JetCeiling
public import Erdos699.JetFactors
public import Erdos699.JetRowLines
import all Erdos699.JetCeiling

/-!
# Degree restrictions at the two boundaries of the (3,5) cut

Depths are in prime order 2,3,5,7 at scale one million. The degree
bounds concern a single factor chosen by its point weight. Line bounds on
the whole product give a stronger, separate conclusion. No assertion
about the existence of a row or of a curve is needed.
-/

@[expose] public section
namespace Erdos699.JetCover.Grid.Boundary

set_option maxHeartbeats 4800000
set_option maxRecDepth 14000

def left : Fin 4 → ℕ := ![720000,706578,720000,720000]
def right : Fin 4 → ℕ := ![720000,710000,713857,720000]

def demand (v : Fin 4 → ℕ) (s : Fin 4 → Fin 8) (t : Fin 8) : ℕ :=
  1000000 - ∑ j : Fin 4, if s j = t then v j else 0

/-- The proof works for arbitrarily large degrees. The point weights
can be scaled independently of the units used to record the depths. -/
theorem excess (b : Fin 36 → ℕ) (S : ℕ) (hS : 0 < S) (q : Fin 8 → ℕ)
    (hc : ∀ t, S * q t ≤ 1000000 * ∑ i with row i = t, b i)
    (d : ℕ) (m : Fin 36 → ℕ) (r : Fin 8 → ℕ)
    (hm : ∀ i, r (row i) ≤ m i) (he : 1000000 * d < ∑ t, q t * r t) :
    S * d < ∑ i, b i * m i := by
  by_contra! h
  have hq (t : Fin 8) : S * q t ≤ ∑ i with row i = t, 1000000 * b i := by
    rw [← Finset.mul_sum]
    exact hc t
  have hu : (∑ i, 1000000 * b i * m i) ≤ (S * 1000000) * d := by
    simp only [Nat.mul_assoc, ← Finset.mul_sum]
    rw [Nat.mul_left_comm S]
    exact Nat.mul_le_mul_left _ h
  have hz := row_bound row _ m _ r hq hm hu
  simp only [Nat.mul_assoc, ← Finset.mul_sum] at hz
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left he hS)) hz

/-- A finite collection of factors. Repetitions can use distinct labels.
Only the summed multiplicities have to dominate the target on each row.
For each factor, one may either bound its point weight directly or supply
the degree, genus and line hypotheses used for an irreducible factor. -/
def ForcesFactor (q : Fin 8 → ℕ) (b : Fin 36 → ℕ) (S K : ℕ) : Prop :=
  ∀ {α : Type} (s : Finset α) (d : ℕ) (r : Fin 8 → ℕ)
    (e : α → ℕ) (u : α → Fin 36 → ℕ),
    (∑ a ∈ s, e a) ≤ d →
    (∀ i, r (row i) ≤ ∑ a ∈ s, u a i) →
    (∀ a ∈ s, (∑ i, b i * u a i) ≤ S * e a ∨
      (3 ≤ e a ∧ (∑ i, u a i * (u a i - 1)) ≤ (e a - 1) * (e a - 2) ∧
        ∀ l, (∑ i, hit l i * u a i) ≤ e a)) →
    1000000 * d < (∑ t, q t * r t) →
    ∃ a ∈ s, 3 ≤ e a ∧ e a ≤ K ∧ S * e a < ∑ i, b i * u a i

theorem factor_criterion (q : Fin 8 → ℕ) (b : Fin 36 → ℕ) (S K : ℕ) (hS : 0 < S)
    (hc : ∀ t, S * q t ≤ 1000000 * ∑ i with row i = t, b i)
    (hb : ∀ (d : ℕ) (m : Fin 36 → ℕ),
      (∑ i, m i * (m i - 1)) ≤ (d - 1) * (d - 2) →
      S * d < (∑ i, b i * m i) → (∀ l, (∑ i, hit l i * m i) ≤ d) → d ≤ K) :
    ForcesFactor q b S K := by
  intro α s d r e u hd hr hf hx
  have h := excess b S hS q hc d (fun i => ∑ a ∈ s, u a i) r hr hx
  obtain ⟨a,ha,hex⟩ := exists_point_excess_factor s b _ e u hd (fun _ => le_rfl) h
  obtain ⟨h3,hg,hl⟩ := (hf a ha).resolve_left hex.not_ge
  exact ⟨a,ha,h3,hb _ _ hg hex hl,hex⟩

/-- Under line conditions on the whole product, no degree can work.
This conclusion needs no assumptions about a factorization. -/
theorem direct_bound {q : Fin 8 → ℕ}
    (hq : q = demand left ![2,0,1,5] ∨ q = demand left ![1,0,2,5] ∨
      q = demand left ![5,1,0,2] ∨ q = demand right ![2,0,1,5] ∨
      q = demand right ![1,0,2,5] ∨ q = demand right ![5,1,0,2])
    (d : ℕ) (m : Fin 36 → ℕ) (r : Fin 8 → ℕ)
    (hm : ∀ i, r (row i) ≤ m i) (hl : ∀ l, (∑ i, hit l i * m i) ≤ d) :
    (∑ t, q t * r t) ≤ 802500 * d := by
  apply row_line_bound q _ d m r hm hl
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def weightsL : Fin 36 → ℕ :=
  ![146711,
    70000,70000,
    44406,51188,44406,
    122631,127369,127369,122631,
    92187,105891,103844,105891,92187,
    0,30514,39486,39486,30514,0,
    24064,66932,103014,111980,103014,66932,24064,
    1,48106,81881,120012,120012,81881,48106,1]

theorem weightsL_bound (d : ℕ) (m : Fin 36 → ℕ)
    (h : (∑ i, m i * (m i - 1)) ≤ (d - 1) * (d - 2))
    (he : 500000 * d < ∑ i, weightsL i * m i)
    (hl : ∀ l, (∑ i, hit l i * m i) ≤ d) : d ≤ 120 := by
  have hd : d ≤ 149 := by
    have hc := genus_cut weightsL 500000 2566711 246321687317
      (by decide +kernel) (by decide +kernel) d m h he
    by_contra! hgt
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 150 ≤ d by omega)
    rw [show 2 * (500000 * (150 + u)) + 2 - 2566711 = 147433291 + 1000000 * u by omega,
      show 150 + u - 1 = 149 + u by omega, show 150 + u - 2 = 148 + u by omega] at hc
    have hp : 246321687317 * (4 * ((149 + u) * (148 + u)) + 36) +
        (14713250732 * u ^ 2 + 2236417467404 * u + 164319489333) = (147433291 + 1000000 * u) ^ 2 := by ring
    omega
  by_contra! hlo
  by_cases h123 : d ≤ 123
  · exact exclude 500000 weightsL 121 123 1 1743 25931479 79983
      ![7126,7126,9584,4680,4680,6481,5907,5907,5694,5694,8376,8728] (by decide +kernel)
      (by decide +kernel) d m (by omega) h123 h he hl
  by_cases h130 : d ≤ 130
  · exact exclude 500000 weightsL 124 130 1 1674 26972206 79881
      ![6477,6477,9844,4786,4786,7544,5086,5086,5352,5352,8716,10375] (by decide +kernel)
      (by decide +kernel) d m (by omega) h130 h he hl
  by_cases h142 : d ≤ 142
  · exact exclude 500000 weightsL 131 142 1 1565 29118874 77343
      ![6043,6043,9196,4472,4472,6106,5426,5426,5883,5883,7874,10519] (by decide +kernel)
      (by decide +kernel) d m (by omega) h142 h he hl
  exact exclude 500000 weightsL 143 149 1 1487 31590368 70361
    ![6247,6247,8140,4287,4287,5924,4919,4919,4834,4834,7571,8152] (by decide +kernel)
    (by decide +kernel) d m (by omega) hd h he hl

theorem left_2015 : ForcesFactor (demand left ![2,0,1,5]) weightsL 500000 120 :=
  factor_criterion _ _ _ _ (by decide) (by decide +kernel) weightsL_bound


theorem left_1025 : ForcesFactor (demand left ![1,0,2,5]) weightsL 500000 120 :=
  factor_criterion _ _ _ _ (by decide) (by decide +kernel) weightsL_bound


def weightsR0 : Fin 36 → ℕ :=
  ![14500,
    7154,7154,
    4435,5130,4435,
    12252,12748,12748,12252,
    9241,10572,10374,10572,9241,
    0,3182,3818,3818,3182,0,
    2294,6693,10398,11230,10398,6693,2294,
    124,4521,8227,12128,12128,8227,4521,124]

theorem weightsR0_bound (d : ℕ) (m : Fin 36 → ℕ)
    (h : (∑ i, m i * (m i - 1)) ≤ (d - 1) * (d - 2))
    (he : 50000 * d < ∑ i, weightsR0 i * m i)
    (hl : ∀ l, (∑ i, hit l i * m i) ≤ d) : d ≤ 145 := by
  have hd : d ≤ 170 := by
    have hc := genus_cut weightsR0 50000 256808 2467782238
      (by decide +kernel) (by decide +kernel) d m h he
    by_contra! hgt
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 171 ≤ d by omega)
    rw [show 2 * (50000 * (171 + u)) + 2 - 256808 = 16843194 + 100000 * u by omega,
      show 171 + u - 1 = 170 + u by omega, show 171 + u - 2 = 169 + u by omega] at hc
    have hp : 2467782238 * (4 * ((170 + u) * (169 + u)) + 36) +
        (128871048 * u ^ 2 + 22326085272 * u + 6809170108) = (16843194 + 100000 * u) ^ 2 := by ring
    omega
  by_contra! hlo
  by_cases h148 : d ≤ 148
  · exact exclude 50000 weightsR0 146 148 1 149 3224305 6606
      ![539,539,709,468,468,563,441,441,499,499,656,784] (by decide +kernel)
      (by decide +kernel) d m (by omega) h148 h he hl
  by_cases h156 : d ≤ 156
  · exact exclude 50000 weightsR0 149 156 1 144 3353658 6465
      ![527,527,694,391,391,542,448,448,490,490,650,867] (by decide +kernel)
      (by decide +kernel) d m (by omega) h156 h he hl
  by_cases h169 : d ≤ 169
  · exact exclude 50000 weightsR0 157 169 1 137 3642922 5696
      ![515,515,679,382,337,409,423,399,480,480,506,571] (by decide +kernel)
      (by decide +kernel) d m (by omega) h169 h he hl
  exact exclude 50000 weightsR0 170 170 1 129 3737317 6426
    ![528,528,797,366,366,476,406,406,461,495,715,882] (by decide +kernel)
    (by decide +kernel) d m (by omega) hd h he hl

theorem right_2015 : ForcesFactor (demand right ![2,0,1,5]) weightsR0 50000 145 :=
  factor_criterion _ _ _ _ (by decide) (by decide +kernel) weightsR0_bound


def weightsR1 : Fin 36 → ℕ :=
  ![14308,
    7250,7250,
    4451,5098,4451,
    12267,12733,12733,12267,
    9252,10560,10376,10560,9252,
    0,3171,3829,3829,3171,0,
    2319,6677,10389,11230,10389,6677,2319,
    153,4511,8222,12114,12114,8222,4511,153]

theorem weightsR1_bound (d : ℕ) (m : Fin 36 → ℕ)
    (h : (∑ i, m i * (m i - 1)) ≤ (d - 1) * (d - 2))
    (he : 50000 * d < ∑ i, weightsR1 i * m i)
    (hl : ∀ l, (∑ i, hit l i * m i) ≤ d) : d ≤ 125 := by
  have hd : d ≤ 150 := by
    have hc := genus_cut weightsR1 50000 256808 2463335316
      (by decide +kernel) (by decide +kernel) d m h he
    by_contra! hgt
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 151 ≤ d by omega)
    rw [show 2 * (50000 * (151 + u)) + 2 - 256808 = 14843194 + 100000 * u by omega,
      show 151 + u - 1 = 150 + u by omega, show 151 + u - 2 = 149 + u by omega] at hc
    have hp : 2463335316 * (4 * ((150 + u) * (149 + u)) + 36) +
        (146658736 * u ^ 2 + 22489762064 * u + 9550799860) = (14843194 + 100000 * u) ^ 2 := by ring
    omega
  by_contra! hlo
  by_cases h129 : d ≤ 129
  · exact exclude 50000 weightsR1 126 129 1 169 2747678 7403
      ![605,605,794,451,451,638,508,508,564,564,757,958] (by decide +kernel)
      (by decide +kernel) d m (by omega) h129 h he hl
  by_cases h138 : d ≤ 138
  · exact exclude 50000 weightsR1 130 138 2 325 5830959 13865
      ![1188,1188,1636,886,886,948,980,980,1110,1110,1453,1500] (by decide +kernel)
      (by decide +kernel) d m (by omega) h138 h he hl
  exact exclude 50000 weightsR1 139 150 1 149 3150929 7061
    ![562,562,783,450,450,565,464,579,527,602,691,826] (by decide +kernel)
    (by decide +kernel) d m (by omega) hd h he hl

theorem right_5102 : ForcesFactor (demand right ![5,1,0,2]) weightsR1 50000 125 :=
  factor_criterion _ _ _ _ (by decide) (by decide +kernel) weightsR1_bound


def weightsR2 : Fin 36 → ℕ :=
  ![14500,
    7000,7000,
    4530,5248,4530,
    12260,12740,12740,12260,
    9239,10587,10348,10587,9239,
    0,3186,3814,3814,3186,0,
    2317,6701,10365,11234,10365,6701,2317,
    154,4538,8203,12105,12105,8203,4538,154]

theorem weightsR2_bound (d : ℕ) (m : Fin 36 → ℕ)
    (h : (∑ i, m i * (m i - 1)) ≤ (d - 1) * (d - 2))
    (he : 50000 * d < ∑ i, weightsR2 i * m i)
    (hl : ∀ l, (∑ i, hit l i * m i) ≤ d) : d ≤ 128 := by
  have hd : d ≤ 152 := by
    have hc := genus_cut weightsR2 50000 256808 2463914346
      (by decide +kernel) (by decide +kernel) d m h he
    by_contra! hgt
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 153 ≤ d by omega)
    rw [show 2 * (50000 * (153 + u)) + 2 - 256808 = 15043194 + 100000 * u by omega,
      show 153 + u - 1 = 152 + u by omega, show 153 + u - 2 = 151 + u by omega] at hc
    have hp : 2463914346 * (4 * ((152 + u) * (151 + u)) + 36) +
        (144342616 * u ^ 2 + 22374612648 * u + 1936527612) = (15043194 + 100000 * u) ^ 2 := by ring
    omega
  by_contra! hlo
  by_cases h134 : d ≤ 134
  · exact exclude 50000 weightsR2 129 134 2 329 5687300 14452
      ![1184,1184,1552,898,898,1174,1036,1036,1106,1106,1446,1832] (by decide +kernel)
      (by decide +kernel) d m (by omega) h134 h he hl
  by_cases h144 : d ≤ 144
  · exact exclude 50000 weightsR2 135 144 1 156 3039766 6885
      ![573,573,751,428,452,532,473,473,537,537,702,854] (by decide +kernel)
      (by decide +kernel) d m (by omega) h144 h he hl
  exact exclude 50000 weightsR2 145 152 1 144 3307972 6725
    ![546,546,716,408,408,533,452,519,514,514,737,832] (by decide +kernel)
    (by decide +kernel) d m (by omega) hd h he hl

theorem right_1025 : ForcesFactor (demand right ![1,0,2,5]) weightsR2 50000 128 :=
  factor_criterion _ _ _ _ (by decide) (by decide +kernel) weightsR2_bound


def weightsL1 : Fin 36 → ℕ :=
  ![280000,
    146711,146711,
    88308,103384,88308,
    246713,253287,253287,246713,
    185376,209355,210538,209355,185376,
    0,61922,78078,78078,61922,0,
    52891,130504,202729,227752,202729,130504,52891,
    1,94837,167060,238102,238102,167060,94837,1]

theorem weightsL1_bound (d : ℕ) (m : Fin 36 → ℕ)
    (h : (∑ i, m i * (m i - 1)) ≤ (d - 1) * (d - 2))
    (he : 1000000 * d < ∑ i, weightsL1 i * m i)
    (hl : ∀ l, (∑ i, hit l i * m i) ≤ d) : d ≤ 79 := by
  have hd : d ≤ 107 := by
    have hc := genus_cut weightsL1 1000000 5133422 979269027612
      (by decide +kernel) (by decide +kernel) d m h he
    by_contra! hgt
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 108 ≤ d by omega)
    rw [show 2 * (1000000 * (108 + u)) + 2 - 5133422 = 210866580 + 2000000 * u by omega,
      show 108 + u - 1 = 107 + u by omega, show 108 + u - 2 = 106 + u by omega] at hc
    have hp : 979269027612 * (4 * ((107 + u) * (106 + u)) + 36) +
        (82923889552 * u ^ 2 + 9129108474576 * u + 1983631201152) = (210866580 + 2000000 * u) ^ 2 := by ring
    omega
  by_contra! hlo
  by_cases h84 : d ≤ 84
  · exact exclude 1000000 weightsL1 80 84 1 4963 33343011 200905
      ![15917,15917,23593,12287,11684,17120,12831,12831,15976,15976,20559,26214] (by decide +kernel)
      (by decide +kernel) d m (by omega) h84 h he hl
  by_cases h94 : d ≤ 94
  · exact exclude 1000000 weightsL1 85 94 1 4455 35585858 215858
      ![18244,18244,25710,13328,13328,16826,16600,16600,16356,16356,19278,24988] (by decide +kernel)
      (by decide +kernel) d m (by omega) h94 h he hl
  exact exclude 1000000 weightsL1 95 107 1 3887 39421836 226539
    ![20217,18805,27596,12825,12825,16624,15088,15088,16169,16169,24892,30241] (by decide +kernel)
    (by decide +kernel) d m (by omega) hd h he hl

theorem left_5102 : ForcesFactor (demand left ![5,1,0,2]) weightsL1 1000000 79 :=
  factor_criterion _ _ _ _ (by decide) (by decide +kernel) weightsL1_bound


/-- The degree-66 vector from `ceilingB_sharp` meets all five point-weight
tests at once. This is a numerical witness only, with no curve asserted. -/
theorem simultaneous_66 : ∃ m : Fin 36 → ℕ,
    (∑ i, m i * (m i - 1)) ≤ (66 - 1) * (66 - 2) ∧
    (∀ l, (∑ i, hit l i * m i) ≤ 66) ∧
    500000 * 66 < (∑ i, weightsL i * m i) ∧
    50000 * 66 < (∑ i, weightsR0 i * m i) ∧
    50000 * 66 < (∑ i, weightsR1 i * m i) ∧
    50000 * 66 < (∑ i, weightsR2 i * m i) ∧
    1000000 * 66 < (∑ i, weightsL1 i * m i) := by
  refine ⟨![21, 11, 10, 5, 6, 5, 16, 17, 17, 16, 12, 14, 14, 14, 12,
    0, 5, 4, 4, 4, 0, 1, 9, 15, 15, 15, 9, 2, 0, 5, 11, 17, 17, 11, 5, 0], ?_⟩
  decide +kernel

end Erdos699.JetCover.Grid.Boundary
