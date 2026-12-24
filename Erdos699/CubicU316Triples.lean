module

public import Erdos699.CubicU316Sieve
import all Erdos699.CubicU316Sieve

/-!
# Restricting the unit exponents in the cubic order of discriminant 316

Only the vanishing third coordinate and the Hessian residue modulo eight
are used. All three exponents remain unbounded. The short lists in the proof
are intermediate certificates checked by the kernel.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U316.Triples
open Erdos699I3.Hessian.U316.Sieve

def modulus : ℕ := 64*73*181*11*19*43*211*271*17*31*12097
def Z (x y : ℤ) : ℤ := Sieve.Z x y
/-- This finite superset groups the exponent triples according to their
projection modulo the odd primes. -/
def survivors : List Box :=
  [(12,0,60477),(30252,30240,30237),(12,40320,40317),(30252,10080,10077),(12,20160,20157),
    (30252,50400,50397),(30244,30240,30237),(4,0,60477),(30244,10080,10077),(4,40320,40317),
    (30244,50400,50397),(4,20160,20157),(30244,30240,30239),(4,0,60479),(30244,10080,10079),
    (4,40320,40319),(30244,50400,50399),(4,20160,20159),(13,40317,40315),(30253,10077,10075),
    (13,20157,20155),(30253,50397,50395),(13,60477,60475),(30253,30237,30235),(30247,10079,10077),
    (7,40319,40317),(30247,50399,50397),(7,20159,20157),(30247,30239,30237),(7,60479,60477)]

def period (m : ℕ) : Box :=
  if m=2 then (2,2,2) else
  if m=4 then (4,4,4) else
  if m=8 then (4,4,4) else
  if m=16 then (8,8,4) else
  if m=73 then (72,72,72) else
  if m=181 then (180,180,180) else
  if m=11 then (60,40,120) else
  if m=19 then (360,180,360) else
  if m=43 then (42,42,42) else
  if m=211 then (210,210,105) else
  if m=271 then (270,270,135) else
  if m=17 then (288,48,288) else
  if m=31 then (960,240,320) else
  if m=32 then (16,16,8) else
  if m=64 then (32,32,16) else
  if m=12097 then (12096,12096,12096) else (1,1,1)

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
private def p0 : Plan := [(2,2,2,2),(4,2,2,2),(8,1,1,1),(16,2,2,1)]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 96000 in
private theorem ok0 : legal r0 p0 = true := by decide +kernel
private def r1 : Box := (8,8,4)
private def p1 : Plan := [(73,9,9,18),(181,5,5,5),(11,1,1,1),(19,1,1,1)]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 96000 in
private theorem ok1 : legal r1 p1 = true := by decide +kernel
private def r2 : Box := (360,360,360)
private def p2 : Plan := [(43,7,7,7),(211,1,1,1),(271,3,3,3)]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 96000 in
private theorem ok2 : legal r2 p2 = true := by decide +kernel
private def r3 : Box := (7560,7560,7560)
private def p3 : Plan := [(17,4,2,4),(31,2,1,2),(32,1,1,1),(64,1,2,1)]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 96000 in
private theorem ok3 : legal r3 p3 = true := by decide +kernel
private def r4 : Box := (60480,30240,60480)
private def p4 : Plan := [(12097,1,2,1)]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 96000 in
private theorem ok4 : legal r4 p4 = true := by decide +kernel
private def r5 : Box := (60480,60480,60480)

private def l0 : List Box :=
  [(0,0,0)]

private def l1_0 : List Box :=
  [(0,2,1)]
private def l1_1 : List Box :=
  [(4,6,1)]
private def l1_2 : List Box :=
  [(0,2,3)]
private def l1_3 : List Box :=
  [(4,6,3)]
private def l1_4 : List Box :=
  [(2,4,1)]
private def l1_5 : List Box :=
  [(6,0,1)]
private def l1_6 : List Box :=
  [(2,4,3)]
private def l1_7 : List Box :=
  [(6,0,3)]
private def l1_8 : List Box :=
  [(1,7,1)]
private def l1_9 : List Box :=
  [(5,3,1)]
private def l1_10 : List Box :=
  [(1,7,3)]
private def l1_11 : List Box :=
  [(5,3,3)]
private def l1_12 : List Box :=
  [(3,1,1)]
private def l1_13 : List Box :=
  [(7,5,1)]
private def l1_14 : List Box :=
  [(3,1,3)]
private def l1_15 : List Box :=
  [(7,5,3)]
private def l1 : List Box := l1_0 ++ l1_1 ++ l1_2 ++ l1_3 ++ l1_4 ++ l1_5 ++ l1_6 ++ l1_7 ++ l1_8 ++ l1_9 ++ l1_10 ++ l1_11 ++ l1_12 ++ l1_13 ++ l1_14 ++ l1_15

private def l2 : List Box :=
  [(178,180,177),(186,180,177),(6,0,357),(358,0,357),(178,180,179),
    (358,0,359),(1,359,357),(181,179,177),(177,255,115),(357,75,295),
    (187,177,175),(7,357,355)]

private def l3 : List Box :=
  [(3778,1260,1257),(3778,3780,3777),(3778,6300,6297),(3786,1260,1257),(3786,3780,3777),
    (3786,6300,6297),(6,0,7557),(6,2520,2517),(6,5040,5037),(7558,0,7557),
    (7558,2520,2517),(7558,5040,5037),(3778,1260,1259),(3778,3780,3779),(3778,6300,6299),
    (7558,0,7559),(7558,2520,2519),(7558,5040,5039),(1,2519,2517),(1,5039,5037),
    (1,7559,7557),(3781,1259,1257),(3781,3779,3777),(3781,6299,6297),(3787,1257,1255),
    (3787,3777,3775),(3787,6297,6295),(7,2517,2515),(7,5037,5035),(7,7557,7555)]

private def l4 : List Box :=
  [(3778,1260,1257),(34018,1260,31497),(11338,8820,23937),(41578,8820,54177),(18898,16380,46617),
    (49138,16380,16377),(26458,23940,8817),(56698,23940,39057),(3778,11340,41577),(34018,11340,11337),
    (11338,18900,3777),(41578,18900,34017),(18898,26460,26457),(49138,26460,56697),(26458,3780,49137),
    (56698,3780,18897),(3778,21420,21417),(34018,21420,51657),(11338,28980,44097),(41578,28980,13857),
    (18898,6300,6297),(49138,6300,36537),(26458,13860,28977),(56698,13860,59217),(6,0,60477),
    (30246,0,30237),(7566,7560,22677),(37806,7560,52917),(15126,15120,45357),(45366,15120,15117),
    (22686,22680,7557),(52926,22680,37797),(6,10080,40317),(30246,10080,10077),(7566,17640,2517),
    (37806,17640,32757),(15126,25200,25197),(45366,25200,55437),(22686,2520,47877),(52926,2520,17637),
    (6,20160,20157),(30246,20160,50397),(7566,27720,42837),(37806,27720,12597),(15126,5040,5037),
    (45366,5040,35277),(22686,12600,27717),(52926,12600,57957),(3778,16380,1259),(34018,16380,31499),
    (11338,23940,23939),(41578,23940,54179),(18898,1260,46619),(49138,1260,16379),(26458,8820,8819),
    (56698,8820,39059),(3778,26460,41579),(34018,26460,11339),(11338,3780,3779),(41578,3780,34019),
    (18898,11340,26459),(49138,11340,56699),(26458,18900,49139),(56698,18900,18899),(3778,6300,21419),
    (34018,6300,51659),(11338,13860,44099),(41578,13860,13859),(18898,21420,6299),(49138,21420,36539),
    (26458,28980,28979),(56698,28980,59219),(1,10079,40317),(30241,10079,10077),(7561,17639,2517),
    (37801,17639,32757),(15121,25199,25197),(45361,25199,55437),(22681,2519,47877),(52921,2519,17637),
    (1,20159,20157),(30241,20159,50397),(7561,27719,42837),(37801,27719,12597),(15121,5039,5037),
    (45361,5039,35277),(22681,12599,27717),(52921,12599,57957),(1,30239,60477),(30241,30239,30237),
    (7561,7559,22677),(37801,7559,52917),(15121,15119,45357),(45361,15119,15117),(22681,22679,7557),
    (52921,22679,37797),(7,10077,40315),(30247,10077,10075),(7567,17637,2515),(37807,17637,32755),
    (15127,25197,25195),(45367,25197,55435),(22687,2517,47875),(52927,2517,17635),(7,20157,20155),
    (30247,20157,50395),(7567,27717,42835),(37807,27717,12595),(15127,5037,5035),(45367,5037,35275),
    (22687,12597,27715),(52927,12597,57955),(7,30237,60475),(30247,30237,30235),(7567,7557,22675),
    (37807,7557,52915),(15127,15117,45355),(45367,15117,15115),(22687,22677,7555),(52927,22677,37795)]

private def l5 : List Box :=
  [(6,0,60477),(30246,30240,30237),(6,40320,40317),(30246,10080,10077),(6,20160,20157),
    (30246,50400,50397),(1,40319,40317),(30241,10079,10077),(1,20159,20157),(30241,50399,50397),
    (1,60479,60477),(30241,30239,30237),(7,40317,40315),(30247,10077,10075),(7,20157,20155),
    (30247,50397,50395),(7,60477,60475),(30247,30237,30235)]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 96000 in
private theorem cut0 : sweep r0 l0 p0 = l1 := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 96000 in
private theorem cut1_0 : sweep r1 l1_0 p1 =
    [] := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 96000 in
private theorem cut1_1 : sweep r1 l1_1 p1 =
    [] := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 96000 in
private theorem cut1_2 : sweep r1 l1_2 p1 =
    [] := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 96000 in
private theorem cut1_3 : sweep r1 l1_3 p1 =
    [] := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 96000 in
private theorem cut1_4 : sweep r1 l1_4 p1 =
    [(178,180,177),(186,180,177)] := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 96000 in
private theorem cut1_5 : sweep r1 l1_5 p1 =
    [(6,0,357),(358,0,357)] := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 96000 in
private theorem cut1_6 : sweep r1 l1_6 p1 =
    [(178,180,179)] := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 96000 in
private theorem cut1_7 : sweep r1 l1_7 p1 =
    [(358,0,359)] := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 96000 in
private theorem cut1_8 : sweep r1 l1_8 p1 =
    [(1,359,357)] := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 96000 in
private theorem cut1_9 : sweep r1 l1_9 p1 =
    [(181,179,177)] := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 96000 in
private theorem cut1_10 : sweep r1 l1_10 p1 =
    [(177,255,115)] := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 96000 in
private theorem cut1_11 : sweep r1 l1_11 p1 =
    [(357,75,295)] := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 96000 in
private theorem cut1_12 : sweep r1 l1_12 p1 =
    [] := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 96000 in
private theorem cut1_13 : sweep r1 l1_13 p1 =
    [] := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 96000 in
private theorem cut1_14 : sweep r1 l1_14 p1 =
    [(187,177,175)] := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 96000 in
private theorem cut1_15 : sweep r1 l1_15 p1 =
    [(7,357,355)] := by decide +kernel

private theorem cut1 : sweep r1 l1 p1 = l2 := by
  simp only [l1,sweep_append,cut1_0,cut1_1,cut1_2,cut1_3,cut1_4,cut1_5,cut1_6,cut1_7,cut1_8,cut1_9,cut1_10,cut1_11,cut1_12,cut1_13,cut1_14,cut1_15]
  rfl

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 96000 in
private theorem cut2 : sweep r2 l2 p2 = l3 := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 96000 in
private theorem cut3 : sweep r3 l3 p3 = l4 := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 96000 in
private theorem cut4 : sweep r4 l4 p4 = l5 := by decide +kernel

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

end Erdos699I3.Hessian.U316.Triples
