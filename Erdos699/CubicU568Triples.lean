module

public import Erdos699.CubicU568Sieve
import all Erdos699.CubicU568Sieve

/-!
# Eight possible exponent triples in the cubic order of discriminant 568

Only the vanishing third coordinate and the Hessian residue modulo eight
are used. All three exponents remain unbounded. The short lists in the proof
are intermediate certificates checked by the kernel.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U568.Triples
open Erdos699I3.Hessian.U568.Sieve

def modulus : ℕ := 32*5*11*17*61*541*577*127*29*631*379
def Z (x y : ℤ) : ℤ := Sieve.Z x y
def survivors : List Box :=
  [(16,5,60474),(30256,5,30234),(45376,5,15114),(15136,5,45354),
    (45367,2,15118),(15127,2,45358),(30247,2,30238),(7,2,60478)]

def period (m : ℕ) : Box :=
  if m=127 then (42,126,126) else if m=29 then (84,840,210) else
  if m=631 then (630,630,630) else if m=379 then (378,54,378) else periods m

def fits (m : ℕ) (t : Box) : Bool :=
  let q := eval m t
  decide (q.2.2%m=0) &&
    (decide (m%8≠0) || decide (Z (-(q.1:ℤ)) q.2.1 % 8 = 1))

def accepts (t : Box) : Prop :=
  ∃ x y : ℤ, Cong modulus (-x,y,0) (point t) ∧ Z x y % 8 = 1

private theorem fits_sound {m : ℕ} {t r : Box} (h : accepts t)
    (hm : 0 < m) (hd : m ∣ modulus) (hc : Cong m (point t) (point r)) : fits m r = true := by
  obtain ⟨x,y,h0,h8⟩ := h
  have hu := ((h0.of_dvd hd).trans hc).trans (Sieve.eval_sound hm r).symm
  have hz : ((eval m r).2.2:ℤ) ≡ 0 [ZMOD (m:ℤ)] := hu.2.2.symm
  have hd' := Int.modEq_zero_iff_dvd.mp hz
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.mod_eq_zero_of_dvd
    (by exact_mod_cast hd')),Bool.or_eq_true_iff.mpr ?_⟩
  by_cases hdiv : m%8=0
  · have hint : (8:ℤ) ∣ m := by exact_mod_cast Nat.dvd_of_mod_eq_zero hdiv
    have hx : x ≡ -((eval m r).1:ℤ) [ZMOD (m:ℤ)] := by simpa [lift] using hu.1.neg
    have hy : y ≡ ((eval m r).2.1:ℤ) [ZMOD (m:ℤ)] := hu.2.1
    exact .inr (decide_eq_true (((Sieve.Z_cong hx hy).of_dvd hint).eq.symm.trans h8))
  exact .inl (decide_eq_true hdiv)

def step (m : ℕ) (r k : Box) (l : List Box) :=
  (l.flatMap (expand r k)).filter (fun t => fits m (remainder t (period m)))

def legal (r : Box) : Plan → Bool
  | [] => true
  | (m,k)::l =>
    decide (0 < m ∧ m ∣ modulus ∧ (period m).1 ∣ r.1*k.1 ∧
      (period m).2.1 ∣ r.2.1*k.2.1 ∧ (period m).2.2 ∣ r.2.2*k.2.2 ∧
      0 < k.1 ∧ 0 < k.2.1 ∧ 0 < k.2.2) &&
    cycle m (period m) && legal (refineBox r k) l

def last (r : Box) : Plan → Box
  | [] => r
  | (_,k)::p => last (refineBox r k) p

def sweep (r : Box) (l : List Box) : Plan → List Box
  | [] => l
  | (m,k)::p => sweep (refineBox r k) (step m r k l) p

private theorem sweep_sound {t : Box} (h : accepts t) (p : Plan) {r : Box} {l : List Box}
    (hr : positive r) (hl : remainder t r ∈ l) (hv : legal r p = true) :
    remainder t (last r p) ∈ sweep r l p := by
  induction p generalizing r l with
  | nil => exact hl
  | cons u p ih =>
    obtain ⟨m,k⟩ := u
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨⟨hm,hd,ha,hb,hc,hk⟩,hcy⟩,hv'⟩ := hv
    have hh : positive (refineBox r k) := ⟨Nat.mul_pos hr.1 hk.1,
      Nat.mul_pos hr.2.1 hk.2.1,Nat.mul_pos hr.2.2 hk.2.2⟩
    refine ih (l:=step m r k l) hh ?_ hv'
    have heq : remainder (remainder t (refineBox r k)) (period m) = remainder t (period m) :=
      Prod.ext (Nat.mod_mod_of_dvd _ ha)
        (Prod.ext (Nat.mod_mod_of_dvd _ hb) (Nat.mod_mod_of_dvd _ hc))
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,hl,Sieve.expand_mem hr hk t⟩,?_⟩
    rw [heq]
    exact fits_sound h hm hd (Sieve.point_cycle hm hcy t)

private theorem sweep_append (r : Box) (l l' : List Box) (p : Plan) :
    sweep r (l++l') p = sweep r l p ++ sweep r l' p := by
  induction p generalizing r l l' with
  | nil => rfl
  | cons u p ih =>
    obtain ⟨m,k⟩ := u
    simp only [sweep,step,List.flatMap_append,List.filter_append]
    apply ih

private def r0 : Box := (1,1,1)
private def p0 : Plan := [(2,2,2,2),(4,2,2,2),(5,3,2,3)]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem ok0 : legal r0 p0 = true := by decide +kernel
private def r1 : Box := (12,8,12)
private def p1 : Plan := [(61,5,15,5),(11,1,1,1)]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem ok1 : legal r1 p1 = true := by decide +kernel
private def r2 : Box := (60,120,60)
private def p2 : Plan := [(541,9,9,9)]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem ok2 : legal r2 p2 = true := by decide +kernel
private def r3 : Box := (540,1080,540)
private def p3 : Plan := [(8,2,1,2),(16,2,2,2),(17,2,1,2),(32,1,2,1),(577,2,2,2)]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem ok3 : legal r3 p3 = true := by decide +kernel
private def r4 : Box := (8640,8640,8640)
private def p4 : Plan := [(127,7,7,7),(29,1,1,1),(631,1,1,1),(379,1,1,1)]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem ok4 : legal r4 p4 = true := by decide +kernel
private def r5 : Box := (60480,60480,60480)

private def l0 : List Box :=
  [(0,0,0)]

private def l1_0 : List Box :=
  [(0,0,1),(0,0,5),(4,0,5),(4,0,9),(8,0,1),
    (8,0,9),(0,6,3),(4,6,7),(8,6,11),(2,0,3),
    (2,0,7),(6,0,7),(6,0,11),(10,0,3),(10,0,11)]
private def l1_1 : List Box :=
  [(2,6,5),(6,6,9),(10,6,1),(0,1,4),(0,5,8),
    (4,1,8),(4,5,0),(8,1,0),(8,5,4),(2,1,6),
    (2,5,10),(6,1,10),(6,5,2),(10,1,2),(10,5,6)]
private def l1_2 : List Box :=
  [(1,4,0),(1,4,8),(5,4,0),(5,4,4),(9,4,4),
    (9,4,8),(1,2,10),(5,2,2),(9,2,6),(3,4,2),
    (3,4,10),(7,4,2),(7,4,6),(11,4,6),(11,4,10)]
private def l1_3 : List Box :=
  [(3,2,0),(7,2,4),(11,2,8),(1,1,3),(1,5,11),
    (5,1,7),(5,5,3),(9,1,11),(9,5,7),(3,1,5),
    (3,5,1),(7,1,9),(7,5,5),(11,1,1),(11,5,9)]
private def l1 : List Box := l1_0 ++ l1_1 ++ l1_2 ++ l1_3

private def l2_0 : List Box :=
  [(8,70,47),(14,48,31),(14,88,31),(50,8,7),(34,40,35),
    (58,0,59),(58,80,59)]
private def l2_1 : List Box :=
  [(38,30,17),(52,85,36),(8,81,12),(56,1,0),(50,41,54),
    (10,5,54),(58,45,42)]
private def l2_2 : List Box :=
  [(5,76,16),(1,2,58),(1,42,58),(37,82,34),(5,98,2),
    (29,18,26),(29,58,26)]
private def l2_3 : List Box :=
  [(35,36,46),(9,41,11),(57,1,59),(57,69,55),(51,81,53),
    (3,109,1),(15,29,13)]
private def l2 : List Box := l2_0 ++ l2_1 ++ l2_2 ++ l2_3

private def l3_0 : List Box :=
  [(178,120,239),(178,480,419),(178,840,59),(358,240,479),(358,600,119),
    (358,960,299),(538,0,539),(538,360,179),(538,720,359),(176,121,240),
    (176,481,420),(176,841,60),(356,241,480),(356,601,120),(356,961,300),
    (536,1,0),(536,361,180),(536,721,360),(10,5,534),(10,365,174),
    (10,725,354),(190,125,234),(190,485,414),(190,845,54),(370,245,474),
    (370,605,114),(370,965,294)]
private def l3_1 : List Box :=
  [(1,2,538),(1,362,178),(1,722,358),(181,122,238),(181,482,418),
    (181,842,58),(361,242,478),(361,602,118),(361,962,298),(29,58,86),
    (29,418,266),(29,778,446),(209,178,326),(209,538,506),(209,898,146),
    (389,298,26),(389,658,206),(389,1018,386),(177,121,239),(177,481,419),
    (177,841,59),(357,241,479),(357,601,119),(357,961,299),(537,1,539),
    (537,361,179),(537,721,359)]
private def l3 : List Box := l3_0 ++ l3_1

private def l4_0 : List Box :=
  [(10,5,8634),(4330,5,4314),(2170,5,6474),(6490,5,2154),(10,5765,2874),
    (4330,5765,7194),(2170,5765,714),(6490,5765,5034),(10,2885,5754),(4330,2885,1434),
    (2170,2885,3594),(6490,2885,7914)]
private def l4_1 : List Box :=
  [(1,2,8638),(4321,2,4318),(2161,2,6478),(6481,2,2158),(1,5762,2878),
    (4321,5762,7198),(2161,5762,718),(6481,5762,5038),(1,2882,5758),(4321,2882,1438),
    (2161,2882,3598),(6481,2882,7918)]
private def l4_2 : List Box :=
  [(1437,5641,2639),(5757,5641,6959),(3597,5641,479),(7917,5641,4799),(1437,2761,5519),
    (5757,2761,1199),(3597,2761,3359),(7917,2761,7679),(1437,8521,8399),(5757,8521,4079),
    (3597,8521,6239),(7917,8521,1919)]
private def l4 : List Box := l4_0 ++ l4_1 ++ l4_2

private def l5 : List Box :=
  [(10,5,60474),(30250,5,30234),(45370,5,15114),(15130,5,45354),(1,2,60478),
    (30241,2,30238),(45361,2,15118),(15121,2,45358)]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut0 : sweep r0 l0 p0 = l1 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_0 : sweep r1 l1_0 p1 =
    [(8,70,47),(14,48,31),(14,88,31),(50,8,7),(34,40,35),
    (58,0,59),(58,80,59)] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_1 : sweep r1 l1_1 p1 =
    [(38,30,17),(52,85,36),(8,81,12),(56,1,0),(50,41,54),
    (10,5,54),(58,45,42)] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_2 : sweep r1 l1_2 p1 =
    [(5,76,16),(1,2,58),(1,42,58),(37,82,34),(5,98,2),
    (29,18,26),(29,58,26),(35,36,46)] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_3 : sweep r1 l1_3 p1 =
    [(9,41,11),(57,1,59),(57,69,55),(51,81,53),(3,109,1),
    (15,29,13)] := by decide +kernel

private theorem cut1 : sweep r1 l1 p1 = l2 := by
  simp only [l1,sweep_append,cut1_0,cut1_1,cut1_2,cut1_3]
  rfl

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut2_0 : sweep r2 l2_0 p2 =
    [(178,120,239),(178,480,419),(178,840,59),(358,240,479),(358,600,119),
    (358,960,299),(538,0,539),(538,360,179),(538,720,359)] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut2_1 : sweep r2 l2_1 p2 =
    [(176,121,240),(176,481,420),(176,841,60),(356,241,480),(356,601,120),
    (356,961,300),(536,1,0),(536,361,180),(536,721,360),(10,5,534),
    (10,365,174),(10,725,354),(190,125,234),(190,485,414),(190,845,54),
    (370,245,474),(370,605,114),(370,965,294)] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut2_2 : sweep r2 l2_2 p2 =
    [(1,2,538),(1,362,178),(1,722,358),(181,122,238),(181,482,418),
    (181,842,58),(361,242,478),(361,602,118),(361,962,298),(29,58,86),
    (29,418,266),(29,778,446),(209,178,326),(209,538,506),(209,898,146),
    (389,298,26),(389,658,206),(389,1018,386)] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut2_3 : sweep r2 l2_3 p2 =
    [(177,121,239),(177,481,419),(177,841,59),(357,241,479),(357,601,119),
    (357,961,299),(537,1,539),(537,361,179),(537,721,359)] := by decide +kernel

private theorem cut2 : sweep r2 l2 p2 = l3 := by
  simp only [l2,sweep_append,cut2_0,cut2_1,cut2_2,cut2_3]
  rfl

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut3_0 : sweep r3 l3_0 p3 =
    [(10,5,8634),(4330,5,4314),(2170,5,6474),(6490,5,2154),(10,5765,2874),
    (4330,5765,7194),(2170,5765,714),(6490,5765,5034),(10,2885,5754),(4330,2885,1434),
    (2170,2885,3594),(6490,2885,7914)] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut3_1 : sweep r3 l3_1 p3 =
    [(1,2,8638),(4321,2,4318),(2161,2,6478),(6481,2,2158),(1,5762,2878),
    (4321,5762,7198),(2161,5762,718),(6481,5762,5038),(1,2882,5758),(4321,2882,1438),
    (2161,2882,3598),(6481,2882,7918),(1437,5641,2639),(5757,5641,6959),(3597,5641,479),
    (7917,5641,4799),(1437,2761,5519),(5757,2761,1199),(3597,2761,3359),(7917,2761,7679),
    (1437,8521,8399),(5757,8521,4079),(3597,8521,6239),(7917,8521,1919)] := by decide +kernel

private theorem cut3 : sweep r3 l3 p3 = l4 := by
  simp only [l3,sweep_append,cut3_0,cut3_1]
  rfl

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut4_0 : sweep r4 l4_0 p4 =
    [(10,5,60474),(30250,5,30234),(45370,5,15114),(15130,5,45354)] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut4_1 : sweep r4 l4_1 p4 =
    [(1,2,60478),(30241,2,30238),(45361,2,15118),(15121,2,45358)] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut4_2 : sweep r4 l4_2 p4 =
    [] := by decide +kernel

private theorem cut4 : sweep r4 l4 p4 = l5 := by
  simp only [l4,sweep_append,cut4_0,cut4_1,cut4_2]
  rfl

private def actual (t : Box) : Box := ((6+t.1)%60480,t.2.1,t.2.2)

private theorem tail : l5.all (fun t => decide (actual t ∈ survivors)) = true := by
  decide +kernel

private theorem complete {t : Box} (h : accepts t) :
    actual (remainder t r5) ∈ survivors := by
  have h0 : remainder t r0 ∈ l0 := by simp [remainder,r0,l0,Nat.mod_one]
  have h1 := sweep_sound h p0 (by unfold positive r0; decide : positive r0) h0 ok0
  rw [cut0] at h1
  change remainder t r1 ∈ l1 at h1
  have h2 := sweep_sound h p1 (by unfold positive r1; decide : positive r1) h1 ok1
  rw [cut1] at h2
  change remainder t r2 ∈ l2 at h2
  have h3 := sweep_sound h p2 (by unfold positive r2; decide : positive r2) h2 ok2
  rw [cut2] at h3
  change remainder t r3 ∈ l3 at h3
  have h4 := sweep_sound h p3 (by unfold positive r3; decide : positive r3) h3 ok3
  rw [cut3] at h4
  change remainder t r4 ∈ l4 at h4
  have h5 := sweep_sound h p4 (by unfold positive r4; decide : positive r4) h4 ok4
  rw [cut4] at h5
  change remainder t r5 ∈ l5 at h5
  exact of_decide_eq_true (List.all_eq_true.mp tail _ h5)

/-- The first coordinate in the resulting list is the actual exponent of π,
including the initial six powers used to enter the periodic part. -/
theorem restrict {a b c : ℕ} {x y : ℤ} (ha : 36 ≤ a)
    (hc : Cong modulus (-x,y,0) (mul (mul (pow pi a) (pow u b)) (pow v c)))
    (h8 : Z x y % 8 = 1) :
    (a%60480,b%60480,c%60480) ∈ survivors := by
  have hh : accepts (a-6,b,c) := by
    refine ⟨x,y,?_,h8⟩
    simp only [point,Nat.add_sub_of_le (show 6 ≤ a by omega)]
    exact hc
  have hv := complete hh
  simp only [actual,remainder,r5,Nat.add_mod_mod,Nat.add_sub_of_le (show 6 ≤ a by omega)] at hv
  exact hv

end Erdos699I3.Hessian.U568.Triples
