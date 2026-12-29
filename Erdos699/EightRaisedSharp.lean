module

public import Erdos699.EightRaisedHorner
public import Erdos699.EightRaisedRoot
import all Erdos699.EightWeightedBox
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A monic grid basis with low translated coefficient heights

For each degree the leading coefficient is one. All bounds are checked
on the exact integer Taylor coefficients, including the shift by zero.
The 253 columns of degree at most 21 have a total cost of 5373 bits.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Raised.Horner
open Finset MvPolynomial MonomialOrder
open Centered (bound)

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 5000
set_option maxRecDepth 20000

private def row : ℕ → List ℤ
  | 0 => []
  | 1 => [-3]
  | 2 => [7, -7]
  | 3 => [14, 18, -10]
  | 4 => [-43, -28, 53, -14]
  | 5 => [87, -71, -168, 102, -18]
  | 6 => [-128, 420, 185, -413, 152, -21]
  | 7 => [-426, -1246, 561, 1263, -916, 230, -25]
  | 8 => [2290, -1050, -3084, -791, 3070, -1477, 299, -28]
  | 9 => [-1612, 512, 6909, -4246, -6816, 6633, -2276, 379, -31]
  | 10 => [2273, -26122, -2853, 25553, 8930, -26334, 14288, -3654, 498, -35]
  | 11 => [-19390, 37752, -53453, -76875, 30453, 76988, -71233, 26926, -5488, 633, -39]
  | 12 => [-211973, 3160, 212756, 40471, -211943, -63087, 216236, -133126, 40843, -7210, 745, -42]
  | 13 => [2603, -69458, -609398, 536078, 615185, -309707, -556653, 601436, -265529, 66024, -9960, 907, -46]
  | 14 => [10262, 1194579, -598914, -1650950, -55486, 1646561, 276140, -1659287, 1181642, -425712, 92043, -12467, 1040, -49]
  | 15 => [4406757, -672309, 1548812, 3644973, -4177079, -3784822, 3477153, 2384158, -3921847, 2136544, -652829, 124952, -15358, 1182, -52]
  | 16 => [14304504, -14295251, -14092809, 8222167, 14309039, 1430258, -14439598, -1096794, 13435626, -10633523, 4330145, -1094065, 181371, -19845, 1385, -56]
  | 17 => [-24399895, -18834804, 41650467, -39069835, -40899138, 35086723, 41941681, -29831861, -27952104, 41976255, -23782001, 7921556, -1724409, 253515, -25070, 1603, -60]
  | 18 => [113079293, 24376801, -113059909, 113200827, 1776628, -113269009, -26691601, 113244978, 10979010, -113090341, 95804187, -43033522, 12343036, -2402960, 323048, -29652, 1779, -63]
  | 19 => [364736942, -52819919, -368186880, -91476651, 314449189, 251650818, -294380464, -251881509, 284860697, 93516196, -260413700, 178767842, -70035651, 18073445, -3225105, 402540, -34632, 1962, -66]
  | 20 => [502277958, 911440786, 470335672, -884766704, -910201931, 351877827, 905039957, 143172470, -913759371, -37067076, 922373494, -850388805, 418393692, -133869029, 29783647, -4722536, 534151, -42231, 2222, -70]
  | 21 => [-132245689, 2180593449, -2724885510, 3011616491, 2239166029, -2793046118, -2952456633, 2000633085, 3000629977, -2303912327, -1614010981, 3050225298, -2052900625, 836343395, -232506514, 46158487, -6645596, 691107, -50720, 2496, -74]
  | i => List.replicate i 0

private def cost (i : ℕ) : ℕ :=
  ([1, 4, 7, 25, 53, 168, 420, 1263, 3090, 9982, 26334, 76988, 216236, 623753, 1661254, 5226509, 14439598, 41976255, 113269930, 368220250, 922373494, 3050225298] : List ℕ).getD i 0

private def bits (i j : ℕ) : ℕ :=
  (([[0, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 17, 18, 20, 21, 23, 24, 26, 27, 29, 30, 32],
    [2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26, 28, 29, 31, 32],
    [3, 5, 6, 8, 9, 11, 12, 14, 15, 17, 18, 20, 21, 23, 24, 26, 27, 29, 30, 32],
    [5, 7, 8, 10, 11, 13, 14, 15, 17, 18, 20, 21, 23, 24, 26, 27, 29, 30, 32],
    [6, 8, 9, 11, 12, 14, 15, 17, 18, 20, 21, 22, 24, 25, 27, 29, 30, 32],
    [8, 10, 11, 13, 14, 15, 17, 18, 19, 21, 23, 24, 26, 27, 29, 30, 32],
    [9, 11, 12, 14, 15, 17, 18, 20, 21, 22, 24, 25, 27, 28, 30, 32],
    [11, 13, 14, 15, 17, 18, 20, 21, 22, 24, 25, 27, 29, 30, 31],
    [12, 14, 15, 17, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31],
    [14, 16, 17, 18, 20, 21, 22, 24, 25, 27, 28, 30, 32],
    [15, 17, 18, 20, 21, 23, 24, 25, 27, 28, 30, 31],
    [17, 19, 20, 21, 22, 24, 25, 27, 28, 30, 31],
    [18, 20, 21, 23, 24, 26, 27, 29, 30, 32],
    [20, 22, 23, 24, 25, 27, 28, 30, 31],
    [21, 23, 24, 26, 27, 29, 30, 31],
    [23, 25, 26, 27, 29, 30, 32],
    [24, 26, 27, 29, 30, 32],
    [26, 28, 29, 30, 32],
    [27, 29, 30, 32],
    [29, 31, 32],
    [30, 32],
    [32]] : List (List ℕ)).getD i []).getD j 0

private theorem data_ok :
    ∀ i ∈ range 22, (row i).length = i ∧
      ∀ t ∈ range 8, (translated (t:ℤ) (row i)).all
        (fun z => decide (z.natAbs ≤ cost i)) = true := by
  decide +kernel

private def term (i : Fin 2) (k : ℕ) := poly i (row k)
private def basis (d : Exp2) := term 0 (d 0) * term 1 (d 1)

private theorem term_ne (i : Fin 2) (k : ℕ) : term i k ≠ 0 := (degree i (row k)).2

private theorem row_length (k : ℕ) : (row k).length = k := by
  by_cases hk : k < 22
  · exact (data_ok k (mem_range.mpr hk)).1
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hk)
  rw [Nat.add_comm]
  simp [row]

private theorem term_degree (i : Fin 2) (k : ℕ) :
    degLex.degree (term i k) = Finsupp.single i k := by
  rw [term,(degree i (row k)).1,row_length]

private theorem basis_degree (d : Exp2) : degLex.degree (basis d) = d := by
  rw [basis,degLex.degree_mul (term_ne _ _) (term_ne _ _),term_degree,term_degree]
  ext i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp

private def combine (L : Finset Exp2) (a : Exp2 → ℤ) : Biv := ∑ d ∈ L, C (a d) * basis d

private theorem combine_ne {L : Finset Exp2} {a : Exp2 → ℤ} (ha : ∃ i ∈ L, a i ≠ 0) :
    combine L a ≠ 0 := by
  obtain ⟨i,hi,hai⟩ := ha
  let S := L.filter fun i => a i ≠ 0
  obtain ⟨d,hd,hm⟩ := exists_max_image S degLex.toSyn ⟨i,mem_filter.mpr ⟨hi,hai⟩⟩
  obtain ⟨hdl,had⟩ := mem_filter.mp hd
  have hcoeff : (combine L a).coeff d = a d * (basis d).coeff d := by
    rw [combine,coeff_sum,sum_eq_single_of_mem d hdl,coeff_C_mul]
    intro e he hne
    rw [coeff_C_mul]
    by_cases hn : a e = 0
    · rw [hn,zero_mul]
    have hl : degLex.toSyn e < degLex.toSyn d :=
      lt_of_le_of_ne (hm e (mem_filter.mpr ⟨he,hn⟩)) (fun h => hne (degLex.toSyn.injective h))
    rw [degLex.coeff_eq_zero_of_lt (by rw [basis_degree];exact hl),mul_zero]
  have hb : (basis d).coeff d ≠ 0 := by
    have hs := degLex.degree_mem_support (show basis d ≠ 0 from mul_ne_zero (term_ne _ _) (term_ne _ _))
    rw [basis_degree] at hs
    exact mem_support_iff.mp hs
  intro h
  rw [h] at hcoeff
  exact mul_ne_zero had hb hcoeff.symm

private theorem combine_degree {k : ℕ} (a : Exp2 → ℤ) : (combine (indices k) a).totalDegree ≤ k := by
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add,← lead_sum (basis d),basis_degree]
  exact mem_indices.mp hd


private theorem local_bound {i : ℕ} (hi : i < 22) {t : ℤ} (ht : 0 ≤ t ∧ t ≤ 7) (k : ℕ) :
    (atIndex (translated t (row i)) k).natAbs ≤ cost i := by
  have h := (data_ok i (mem_range.mpr hi)).2 t.toNat (mem_range.mpr (by omega))
  rw [Int.toNat_of_nonneg ht.1] at h
  exact at_bound h k

private theorem basis_bound {p : Fin 2 → ℤ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 7)
    {d : Exp2} (hd : d ∈ indices 21) :
    bound (shiftAt p (basis d)) (cost (d 0) * cost (d 1)) := by
  have hh := mem_indices.mp hd
  intro e
  rw [basis,term,term,product_coeff,Int.natAbs_mul]
  exact Nat.mul_le_mul (local_bound (by omega) (hp 0) _) (local_bound (by omega) (hp 1) _)

private theorem basic_bound {d : Exp2} (hd : d ∈ indices 21) :
    bound (basis d) (cost (d 0) * cost (d 1)) := by
  have hs : (shiftAt (fun _ => 0)).toAlgHom = AlgHom.id ℤ Biv := by
    apply MvPolynomial.algHom_ext
    intro i
    have hx : shiftAt (fun _ => 0) (X i) = X i + C 0 := aeval_X _ _
    change shiftAt (fun _ => 0) (X i) = X i
    rw [hx, map_zero, add_zero]
  have hs' : shiftAt (fun _ => 0) (basis d) = basis d := DFunLike.congr_fun hs (basis d)
  have h := basis_bound (p:=fun _ => 0) (by intro i;decide) hd
  rwa [hs'] at h

private theorem entries : ∀ i ∈ range 22, ∀ j ∈ range (22-i),
    cost i * cost j ≤ 2^(bits i j) ∧ bits i j ≤ 32 := by
  decide +kernel

private theorem entry {d : Exp2} (hd : d ∈ indices 21) :
    cost (d 0) * cost (d 1) ≤ 2^(bits (d 0) (d 1)) ∧ bits (d 0) (d 1) ≤ 32 := by
  have := mem_indices.mp hd
  exact entries _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega))

private theorem combine_bound {k R : ℕ} (hk : k ≤ 21) {a : Exp2 → ℤ}
    (ha : ∀ i ∈ indices k, (a i).natAbs ≤ 2^R)
    (hb : ∀ i ∈ indices k, cost (i 0)*cost (i 1) ≤ 2^32)
    (hc : (indices k).card ≤ 2^8) : bound (combine (indices k) a) (2^(R+40)) := by
  intro d
  rw [combine,coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => 2^R*2^32) (fun i hi => ?_)).trans ?_
  · rw [coeff_C_mul,Int.natAbs_mul]
    exact Nat.mul_le_mul (ha _ hi) ((basic_bound (d:=i) (mem_indices.mpr ((mem_indices.mp hi).trans hk)) _).trans (hb _ hi))
  rw [sum_const,smul_eq_mul]
  refine (Nat.mul_le_mul_right _ hc).trans_eq ?_
  rw [← pow_add,← pow_add,show 8+(R+32)=R+40 by omega]

private theorem build {k r t : ℕ} (hk : k ≤ 21) (hr0 : 32 ≤ r)
    (room : (r + 8)*t < ∑ d ∈ indices k, (r - bits (d 0) (d 1)))
     {S : Finset GridPt} {m : GridPt → ℕ}
    (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (ht : (∑ p ∈ S, m p * (m p + 1) / 2) ≤ t) :
    ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ k ∧ (∀ d, (F.coeff d).natAbs ≤ 2^(r+40)) ∧
      ∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < m p → (shiftAt (center p) F).coeff d = 0 := by
  let J := S.sigma fun p => jetIndices (m p)
  let H (d : Exp2) := bits (d 0) (d 1)
  have hl : (indices k).card < 2^8 := by
    rw [Multi.size,Multi.triangle]
    exact (Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right hk 1)
      (Nat.add_le_add_right hk 2))).trans_lt (by decide)
  let hentry := fun {d : Exp2} (hd : d ∈ indices k) => entry (d:=d)
    (mem_indices.mpr ((mem_indices.mp hd).trans hk))
  have hh (d : Exp2) (hd : d ∈ indices k) : H d ≤ r :=
    (hentry hd).2.trans hr0
  have hr : (r+8)*J.card < ∑ d ∈ indices k, (r-H d) := by
    simp only [J,card_sigma,jetIndices_card]
    exact (Nat.mul_le_mul_left _ ht).trans_lt room
  let M (d : Exp2) (x : Σ _p : GridPt, Exp2) := (shiftAt (center x.1) (basis d)).coeff x.2
  have hM (d) (hd : d ∈ indices k) (x) (hx : x ∈ J) : (M d x).natAbs ≤ 2^(H d) := by
    obtain ⟨hu,hv⟩ := hg x.1 (mem_sigma.mp hx).1
    have hp (i : Fin 2) : 0 ≤ center x.1 i ∧ center x.1 i ≤ 7 := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp [center] <;> omega
    exact (basis_bound hp (d:=d) (mem_indices.mpr ((mem_indices.mp hd).trans hk)) x.2).trans (hentry hd).1
  obtain ⟨a,ha,hb,hz⟩ := Decic.weighted_dependence _ _ H hl hh hr M hM
  refine ⟨combine (indices k) a,combine_ne ha,combine_degree _,?_,?_⟩
  · intro d
    exact combine_bound hk hb (fun _ hd => (hentry hd).1.trans
      (Nat.pow_le_pow_right (by decide) (hentry hd).2)) hl.le d
  intro p hp e he
  rw [combine,map_sum,coeff_sum]
  refine Eq.trans (sum_congr rfl ?_) (hz ⟨p,e⟩ (mem_sigma.mpr ⟨hp,mem_jetIndices he⟩))
  intro d _
  have hC (z : ℤ) : shiftAt (center p) (C z) = C z := aeval_C _ _
  rw [map_mul,hC,coeff_C_mul]

private theorem room16 : (3711 + 8)*152 < ∑ d ∈ indices 16, (3711 - bits (d 0) (d 1)) := by
  rw [indices,sum_image]
  · simp only [coords, sum_sigma,expPair_zero,expPair_one]
    decide +kernel
  rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
  have h0 := congrArg (fun e : Exp2 => e 0) he
  have h1 := congrArg (fun e : Exp2 => e 1) he
  simp at h0 h1
  subst c d
  rfl

theorem interpolate16 {S : Finset GridPt} {m : GridPt → ℕ}
    (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (ht : (∑ p ∈ S, m p * (m p + 1) / 2) ≤ 152) :
    ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ 16 ∧ (∀ d, (F.coeff d).natAbs ≤ 2^3751) ∧
      ∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < m p → (shiftAt (center p) F).coeff d = 0 := by
  exact build (k:=16) (r:=3711) (by decide) (by decide) room16 hg ht

private theorem room21 : (3700 + 8)*251 < ∑ d ∈ indices 21, (3700 - bits (d 0) (d 1)) := by
  rw [indices,sum_image]
  · simp only [coords, sum_sigma,expPair_zero,expPair_one]
    decide +kernel
  rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
  have h0 := congrArg (fun e : Exp2 => e 0) he
  have h1 := congrArg (fun e : Exp2 => e 1) he
  simp at h0 h1
  subst c d
  rfl

theorem interpolate21 {S : Finset GridPt} {m : GridPt → ℕ}
    (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (ht : (∑ p ∈ S, m p * (m p + 1) / 2) ≤ 251) :
    ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ 21 ∧ (∀ d, (F.coeff d).natAbs ≤ 2^3740) ∧
      ∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < m p → (shiftAt (center p) F).coeff d = 0 := by
  exact build (k:=21) (r:=3700) (by decide) (by decide) room21 hg ht

end Erdos699.Peaks.Eight.Quint.Raised.Horner
