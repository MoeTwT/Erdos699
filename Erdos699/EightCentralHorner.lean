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
The 465 columns of degree at most 29 have a total cost of 13773 bits.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Raised.Horner.Nine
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
  | 22 => [396737067, -6674026036, 10355249979, -11759734983, -3705881596, 10618304383, 6064323781, -8954355888, -7001256846, 9912366958, 2538120616, -10764686875, 9208927173, -4561930810, 1533862937, -370981975, 66095275, -8718917, 843267, -58208, 2718, -77]
  | 23 => [-1190211201, 20418815175, -37739775973, 45634454928, -642090195, -35560794745, -7574666960, 32927391445, 12049414650, -36738357720, 2298005110, 34832181241, -38391468394, 22894719603, -9163519621, 2646808862, -569267800, 92252026, -11248718, 1017891, -66362, 2949, -80]
  | 24 => [3570633603, -62446656726, 133638143094, -174643140757, 47560725513, 106040294040, -12836793865, -106356841295, -3220852505, 122264487810, -43632373050, -102198538613, 150006586423, -107075627203, 50385278466, -17103946207, 4354612262, -846023878, 125998180, -14302391, 1216977, -75209, 3189, -83]
  | 25 => [-10711900809, 190910603781, -463361086008, 657567565365, -317325317296, -270560156607, 144550675635, 306233730020, -96694283780, -370014315935, 253161606960, 262963242789, -552218297882, 471233468032, -258231462601, 101697117087, -30167782993, 6892683896, -1224018418, 168905353, -17953322, 1442604, -84776, 3438, -86]
  | 26 => [32135702427, -583443712152, 1580993861805, -2436063782103, 1609543517253, 494355152525, -704212183512, -774150514425, 596316581360, 1013348664025, -1129499136815, -535728121407, 1919618136435, -1965918701978, 1245927855835, -563322813862, 192200466066, -50845834681, 10564739150, -1730734477, 222765319, -22281134, 1696932, -95090, 3696, -89]
  | 27 => [-96407107281, 1782466838883, -5326425297567, 8889185208114, -7264694333862, 126478059678, 2606991703061, 1618239359763, -2563100258505, -2443729410715, 4401846074470, 477685227406, -6294582530712, 7817374242369, -5703702269483, 2935896297421, -1139924212060, 344737970109, -82540052131, 15756942581, -2399030434, 289608721, -27371930, 1982202, -106178, 3963, -92]
  | 28 => [289221321843, -5443807623930, 17761742731584, -31993980921909, 30683268209700, -7644128512896, -7694497049505, -2247726376228, 9307540135278, 4768087973640, -15649267634125, 2968790392252, 19361432819542, -29746705257819, 24928481050818, -14511391161746, 6355668933601, -2174138122387, 592358126502, -129810879874, 22954033883, -3267856597, 371724511, -33318536, 2300736, -118067, 4239, -95]
  | 29 => [-867663965529, 16620644193633, -58729035818682, 113743685497311, -124043785551009, 53615653748388, 15439362635619, -951317920821, -30170346782062, -4996723785642, 51715890876015, -24555638810881, -55115508066374, 108601548592999, -104532148410273, 68462654536056, -33578397962549, 12878083300762, -3951212501893, 981790766124, -198672981523, 32757603674, -4383030130, 471680119, -40220744, 2654937, -130784, 4524, -98]
  | i => List.replicate i 0

private def cost (i : ℕ) : ℕ :=
  ([1, 4, 7, 25, 53, 168, 420, 1263, 3090, 9982, 26334, 76988, 216236, 623753, 1661254, 5226509, 14439598, 41976255, 113269930, 368220250, 922373494, 3050225298, 12214720242, 60622740412, 287910432944, 1425529943296, 7028895524224, 34097045714432, 162906777926656, 767653646958592] : List ℕ).getD i 0

private def bits (i j : ℕ) : ℕ :=
  (([[0, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 17, 18, 20, 21, 23, 24, 26, 27, 29, 30, 32, 34, 36, 39, 41, 43, 45, 48, 50],
    [2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26, 28, 29, 31, 32, 34, 36, 38, 41, 43, 45, 47, 50],
    [3, 5, 6, 8, 9, 11, 12, 14, 15, 17, 18, 20, 21, 23, 24, 26, 27, 29, 30, 32, 33, 35, 37, 39, 41, 44, 46, 48],
    [5, 7, 8, 10, 11, 13, 14, 15, 17, 18, 20, 21, 23, 24, 26, 27, 29, 30, 32, 34, 35, 37, 39, 41, 43, 46, 48],
    [6, 8, 9, 11, 12, 14, 15, 17, 18, 20, 21, 22, 24, 25, 27, 29, 30, 32, 33, 35, 36, 38, 40, 42, 44, 47],
    [8, 10, 11, 13, 14, 15, 17, 18, 19, 21, 23, 24, 26, 27, 29, 30, 32, 33, 35, 36, 38, 39, 41, 44, 46],
    [9, 11, 12, 14, 15, 17, 18, 20, 21, 22, 24, 25, 27, 28, 30, 32, 33, 35, 36, 38, 39, 41, 43, 45],
    [11, 13, 14, 15, 17, 18, 20, 21, 22, 24, 25, 27, 29, 30, 31, 33, 35, 36, 38, 39, 41, 42, 44],
    [12, 14, 15, 17, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31, 33, 34, 36, 37, 39, 41, 42, 44],
    [14, 16, 17, 18, 20, 21, 22, 24, 25, 27, 28, 30, 32, 33, 34, 36, 38, 39, 41, 42, 44],
    [15, 17, 18, 20, 21, 23, 24, 25, 27, 28, 30, 31, 33, 34, 36, 38, 39, 41, 42, 44],
    [17, 19, 20, 21, 22, 24, 25, 27, 28, 30, 31, 33, 34, 36, 37, 39, 41, 42, 43],
    [18, 20, 21, 23, 24, 26, 27, 29, 30, 32, 33, 34, 36, 37, 39, 41, 42, 44],
    [20, 22, 23, 24, 25, 27, 28, 30, 31, 33, 34, 36, 37, 39, 40, 42, 44],
    [21, 23, 24, 26, 27, 29, 30, 31, 33, 34, 36, 37, 39, 40, 42, 43],
    [23, 25, 26, 27, 29, 30, 32, 33, 34, 36, 38, 39, 41, 42, 43],
    [24, 26, 27, 29, 30, 32, 33, 35, 36, 38, 39, 41, 42, 44],
    [26, 28, 29, 30, 32, 33, 35, 36, 37, 39, 41, 42, 44],
    [27, 29, 30, 32, 33, 35, 36, 38, 39, 41, 42, 43],
    [29, 31, 32, 34, 35, 36, 38, 39, 41, 42, 44],
    [30, 32, 33, 35, 36, 38, 39, 41, 42, 44],
    [32, 34, 35, 37, 38, 39, 41, 42, 44],
    [34, 36, 37, 39, 40, 41, 43, 44],
    [36, 38, 39, 41, 42, 44, 45],
    [39, 41, 41, 43, 44, 46],
    [41, 43, 44, 46, 47],
    [43, 45, 46, 48],
    [45, 47, 48],
    [48, 50],
    [50]] : List (List ℕ)).getD i []).getD j 0

private theorem data_ok :
    ∀ i ∈ range 30, (row i).length = i ∧
      ∀ t ∈ range 8, (translated (t:ℤ) (row i)).all
        (fun z => decide (z.natAbs ≤ cost i)) = true := by
  decide +kernel

private def term (i : Fin 2) (k : ℕ) := poly i (row k)
private def basis (d : Exp2) := term 0 (d 0) * term 1 (d 1)

private theorem term_ne (i : Fin 2) (k : ℕ) : term i k ≠ 0 := (degree i (row k)).2

private theorem row_length (k : ℕ) : (row k).length = k := by
  by_cases hk : k < 30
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


private theorem local_bound {i : ℕ} (hi : i < 30) {t : ℤ} (ht : 0 ≤ t ∧ t ≤ 7) (k : ℕ) :
    (atIndex (translated t (row i)) k).natAbs ≤ cost i := by
  have h := (data_ok i (mem_range.mpr hi)).2 t.toNat (mem_range.mpr (by omega))
  rw [Int.toNat_of_nonneg ht.1] at h
  exact at_bound h k

private theorem basis_bound {p : Fin 2 → ℤ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 7)
    {d : Exp2} (hd : d ∈ indices 29) :
    bound (shiftAt p (basis d)) (cost (d 0) * cost (d 1)) := by
  have hh := mem_indices.mp hd
  intro e
  rw [basis,term,term,product_coeff,Int.natAbs_mul]
  exact Nat.mul_le_mul (local_bound (by omega) (hp 0) _) (local_bound (by omega) (hp 1) _)

private theorem basic_bound {d : Exp2} (hd : d ∈ indices 29) :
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

private theorem entries : ∀ i ∈ range 30, ∀ j ∈ range (30-i),
    cost i * cost j ≤ 2^(bits i j) ∧ bits i j ≤ 50 := by
  decide +kernel

private theorem entry {d : Exp2} (hd : d ∈ indices 29) :
    cost (d 0) * cost (d 1) ≤ 2^(bits (d 0) (d 1)) ∧ bits (d 0) (d 1) ≤ 50 := by
  have := mem_indices.mp hd
  exact entries _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega))

private theorem combine_bound {k R : ℕ} (hk : k ≤ 29) {a : Exp2 → ℤ}
    (ha : ∀ i ∈ indices k, (a i).natAbs ≤ 2^R)
    (hb : ∀ i ∈ indices k, cost (i 0)*cost (i 1) ≤ 2^50)
    (hc : (indices k).card ≤ 2^9) : bound (combine (indices k) a) (2^(R+59)) := by
  intro d
  rw [combine,coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => 2^R*2^50) (fun i hi => ?_)).trans ?_
  · rw [coeff_C_mul,Int.natAbs_mul]
    exact Nat.mul_le_mul (ha _ hi) ((basic_bound (d:=i) (mem_indices.mpr ((mem_indices.mp hi).trans hk)) _).trans (hb _ hi))
  rw [sum_const,smul_eq_mul]
  refine (Nat.mul_le_mul_right _ hc).trans_eq ?_
  rw [← pow_add,← pow_add,show 9+(R+50)=R+59 by omega]

private theorem build {k r t : ℕ} (hk : k ≤ 29) (hr0 : 50 ≤ r)
    (room : (r + 9)*t < ∑ d ∈ indices k, (r - bits (d 0) (d 1)))
     {S : Finset GridPt} {m : GridPt → ℕ}
    (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (ht : (∑ p ∈ S, m p * (m p + 1) / 2) ≤ t) :
    ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ k ∧ (∀ d, (F.coeff d).natAbs ≤ 2^(r+59)) ∧
      ∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < m p → (shiftAt (center p) F).coeff d = 0 := by
  let J := S.sigma fun p => jetIndices (m p)
  let H (d : Exp2) := bits (d 0) (d 1)
  have hl : (indices k).card < 2^9 := by
    rw [Multi.size,Multi.triangle]
    exact (Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right hk 1)
      (Nat.add_le_add_right hk 2))).trans_lt (by decide)
  let hentry := fun {d : Exp2} (hd : d ∈ indices k) => entry (d:=d)
    (mem_indices.mpr ((mem_indices.mp hd).trans hk))
  have hh (d : Exp2) (hd : d ∈ indices k) : H d ≤ r :=
    (hentry hd).2.trans hr0
  have hr : (r+9)*J.card < ∑ d ∈ indices k, (r-H d) := by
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

private theorem room29 : (3681 + 9)*460 < ∑ d ∈ indices 29, (3681 - bits (d 0) (d 1)) := by
  rw [indices,sum_image]
  · simp only [coords, sum_sigma,expPair_zero,expPair_one]
    decide +kernel
  rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
  have h0 := congrArg (fun e : Exp2 => e 0) he
  have h1 := congrArg (fun e : Exp2 => e 1) he
  simp at h0 h1
  subst c d
  rfl

theorem interpolate29 {S : Finset GridPt} {m : GridPt → ℕ}
    (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (ht : (∑ p ∈ S, m p * (m p + 1) / 2) ≤ 460) :
    ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ 29 ∧ (∀ d, (F.coeff d).natAbs ≤ 2^3740) ∧
      ∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < m p → (shiftAt (center p) F).coeff d = 0 := by
  exact build (k:=29) (r:=3681) (by decide) (by decide) room29 hg ht

end Erdos699.Peaks.Eight.Quint.Raised.Horner.Nine
