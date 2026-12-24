module

public import Erdos699.CubicUnitsSieve
import all Erdos699.CubicUnitsSieve

/-!
# Restricting the unit exponents for discriminants 229 and 469

Only the zero third coordinate and the Hessian residue modulo eight enter
this step. The resulting six and nine residue triples cover arbitrarily
large exponents. Each finite refinement is checked by the kernel.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Units.Triples
open Erdos699I3.Hessian.Units.Sieve

def modulus (s : Bool) : ℕ :=
  if s then 64*11*61*97*17*19*433*7*1009 else 64*37*7*193*241*13*41*449*541

def period (s : Bool) : ℕ := if s then 30240 else 60480

def survivors (s : Bool) : List Box :=
  if s then
    [(13,10077,20154),(13,20157,10074),(13,30237,30234),(10093,10077,20154),(10093,20157,10074),
    (10093,30237,30234),(20173,10077,20154),(20173,20157,10074),(20173,30237,30234)]
  else
    [(6,20156,60477),(6,40316,60477),(6,60476,60477),(9,20156,60477),(9,40316,60477),
    (9,60476,60477)]

private def periods (s : Bool) (m : ℕ) : Box :=
  if s then
    if m=4 then (6,6,6) else
    if m=8 then (6,12,12) else
    if m=11 then (120,60,12) else
    if m=61 then (60,60,60) else
    if m=16 then (6,24,24) else
    if m=97 then (96,96,24) else
    if m=32 then (12,48,48) else
    if m=64 then (24,96,96) else
    if m=17 then (32,24,288) else
    if m=19 then (360,360,360) else
    if m=433 then (432,432,108) else
    if m=7 then (21,42,21) else
    if m=1009 then (1008,1008,1008) else (1,1,1)
  else
    if m=4 then (3,3,6) else
    if m=8 then (6,6,12) else
    if m=37 then (36,36,12) else
    if m=16 then (12,12,24) else
    if m=32 then (24,24,48) else
    if m=7 then (48,48,48) else
    if m=64 then (48,48,96) else
    if m=193 then (192,96,192) else
    if m=241 then (240,240,240) else
    if m=13 then (84,56,168) else
    if m=41 then (1680,1680,420) else
    if m=449 then (448,448,448) else
    if m=541 then (540,540,540) else (1,1,1)

private def fits (s : Bool) (m : ℕ) (t : Box) : Bool :=
  let q := eval s m t
  decide (q.2.2%m=0) &&
    (decide (m%8≠0) || decide (Z s (-(q.1:ℤ)) q.2.1 % 8 = 1))

private def accepts (s : Bool) (t : Box) : Prop :=
  ∃ x y : ℤ, Cong (modulus s) (-x,y,0) (point s t) ∧ Z s x y % 8 = 1

variable {s : Bool}

private theorem fits_sound {m : ℕ} {t r : Box} (h : accepts s t)
    (hm : 0 < m) (hd : m ∣ modulus s) (hc : Cong m (point s t) (point s r)) : fits s m r = true := by
  obtain ⟨x,y,h0,h8⟩ := h
  have hu := ((h0.of_dvd hd).trans hc).trans (Sieve.eval_sound hm r).symm
  have hz : ((eval s m r).2.2:ℤ) ≡ 0 [ZMOD (m:ℤ)] := hu.2.2.symm
  have hd' := Int.modEq_zero_iff_dvd.mp hz
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.mod_eq_zero_of_dvd
    (by exact_mod_cast hd')),Bool.or_eq_true_iff.mpr ?_⟩
  by_cases hdiv : m%8=0
  · have hint : (8:ℤ) ∣ m := by exact_mod_cast Nat.dvd_of_mod_eq_zero hdiv
    have hx : x ≡ -((eval s m r).1:ℤ) [ZMOD (m:ℤ)] := by simpa [lift] using hu.1.neg
    have hy : y ≡ ((eval s m r).2.1:ℤ) [ZMOD (m:ℤ)] := hu.2.1
    exact .inr (decide_eq_true (((Sieve.Z_cong (s:=s) hx hy).of_dvd hint).eq.symm.trans h8))
  exact .inl (decide_eq_true hdiv)

private def step (s : Bool) (m : ℕ) (r k : Box) (l : List Box) :=
  (l.flatMap (expand r k)).filter (fun t => fits s m (remainder t (periods s m)))

private def legal (s : Bool) (r : Box) : Plan → Bool
  | [] => true
  | (m,k)::l =>
    decide (0 < m ∧ m ∣ modulus s ∧ (periods s m).1 ∣ r.1*k.1 ∧
      (periods s m).2.1 ∣ r.2.1*k.2.1 ∧ (periods s m).2.2 ∣ r.2.2*k.2.2 ∧
      0 < k.1 ∧ 0 < k.2.1 ∧ 0 < k.2.2) &&
    cycle s m (periods s m) && legal s (refineBox r k) l

private def last (r : Box) : Plan → Box
  | [] => r
  | (_,k)::p => last (refineBox r k) p

private def sweep (s : Bool) (r : Box) (l : List Box) : Plan → List Box
  | [] => l
  | (m,k)::p => sweep s (refineBox r k) (step s m r k l) p

private theorem sweep_sound {t : Box} (h : accepts s t) (p : Plan) {r : Box} {l : List Box}
    (hr : positive r) (hl : remainder t r ∈ l) (hv : legal s r p = true) :
    remainder t (last r p) ∈ sweep s r l p := by
  induction p generalizing r l with
  | nil => exact hl
  | cons u p ih =>
    obtain ⟨m,k⟩ := u
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨⟨hm,hd,ha,hb,hc,hk⟩,hcy⟩,hv'⟩ := hv
    have hh : positive (refineBox r k) := ⟨Nat.mul_pos hr.1 hk.1,
      Nat.mul_pos hr.2.1 hk.2.1,Nat.mul_pos hr.2.2 hk.2.2⟩
    refine ih (l:=step s m r k l) hh ?_ hv'
    have heq : remainder (remainder t (refineBox r k)) (periods s m) = remainder t (periods s m) :=
      Prod.ext (Nat.mod_mod_of_dvd _ ha)
        (Prod.ext (Nat.mod_mod_of_dvd _ hb) (Nat.mod_mod_of_dvd _ hc))
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,hl,Sieve.expand_mem hr hk t⟩,?_⟩
    rw [heq]
    exact fits_sound h hm hd (Sieve.point_cycle hm hcy t)

private theorem sweep_append (r : Box) (l l' : List Box) (p : Plan) :
    sweep s r (l++l') p = sweep s r l p ++ sweep s r l' p := by
  induction p generalizing r l l' with
  | nil => rfl
  | cons u p ih =>
    obtain ⟨m,k⟩ := u
    simp only [sweep,step,List.flatMap_append,List.filter_append]
    apply ih

private def actual (s : Bool) (t : Box) : Box := ((6+t.1)%period s,t.2.1,t.2.2)

namespace D229

private def r0 : Box := (1,1,1)
private def p0 : Plan := [(4,3,3,6),(8,2,2,2),(37,6,6,1),(16,1,1,2),(32,2,2,2),
    (7,2,2,1),(64,1,1,2),(193,4,2,2)]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem ok0 : legal false r0 p0 = true := by decide +kernel
private def r1 : Box := (576,288,192)
private def p1 : Plan := [(241,5,5,5)]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem ok1 : legal false r1 p1 = true := by decide +kernel
private def r2 : Box := (2880,1440,960)
private def p2 : Plan := [(13,7,7,7),(41,1,1,1),(449,1,2,1),(541,3,3,9)]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem ok2 : legal false r2 p2 = true := by decide +kernel
private def r3 : Box := (60480,60480,60480)

private def l0 : List Box :=
  [(0,0,0)]

private def l1 : List Box :=
  [(210,48,89),(498,192,185),(159,126,179),(447,270,83),(0,284,189),
    (288,140,93),(219,248,177),(507,104,81),(3,284,189),(291,140,93)]

private def l2_0 : List Box :=
  [(0,1436,957),(576,284,381),(1152,572,765),(1728,860,189),(2304,1148,573),
    (288,140,669),(864,428,93),(1440,716,477),(2016,1004,861),(2592,1292,285)]
private def l2_1 : List Box :=
  [(3,1436,957),(579,284,381),(1155,572,765),(1731,860,189),(2307,1148,573),
    (291,140,669),(867,428,93),(1443,716,477),(2019,1004,861),(2595,1292,285)]
private def l2 : List Box := l2_0 ++ l2_1

private def l3 : List Box :=
  [(0,20156,60477),(0,40316,60477),(0,60476,60477),(3,20156,60477),(3,40316,60477),
    (3,60476,60477)]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut0 : sweep false r0 l0 p0 = l1 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1 : sweep false r1 l1 p1 = l2 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut2_0 : sweep false r2 l2_0 p2 =
    [(0,20156,60477),(0,40316,60477),(0,60476,60477)] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut2_1 : sweep false r2 l2_1 p2 =
    [(3,20156,60477),(3,40316,60477),(3,60476,60477)] := by decide +kernel

private theorem cut2 : sweep false r2 l2 p2 = l3 := by
  simp only [l2,sweep_append,cut2_0,cut2_1]
  rfl

private theorem tail : l3.all (fun t => decide (actual false t ∈ survivors false)) = true := by
  decide +kernel

private theorem complete {t : Box} (h : accepts false t) :
    actual false (remainder t (period false,period false,period false)) ∈ survivors false := by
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
  exact of_decide_eq_true (List.all_eq_true.mp tail _ h3)

end D229

namespace D469

private def r0 : Box := (1,1,1)
private def p0 : Plan := [(4,6,6,6),(8,1,2,2)]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem ok0 : legal true r0 p0 = true := by decide +kernel
private def r1 : Box := (6,12,12)
private def p1 : Plan := [(11,20,5,1),(61,1,1,5)]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem ok1 : legal true r1 p1 = true := by decide +kernel
private def r2 : Box := (120,60,60)
private def p2 : Plan := [(16,1,2,2),(97,4,4,1),(32,1,1,2),(64,1,1,2),(17,1,1,3),
    (19,3,3,1),(433,3,3,3)]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem ok2 : legal true r2 p2 = true := by decide +kernel
private def r3 : Box := (4320,4320,4320)
private def p3 : Plan := [(7,7,7,7),(1009,1,1,1)]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem ok3 : legal true r3 p3 = true := by decide +kernel
private def r4 : Box := (30240,30240,30240)

private def l0 : List Box :=
  [(0,0,0)]

private def l1_0 : List Box :=
  [(0,1,2),(0,1,8),(0,7,2),(0,7,8),(0,3,4),
    (0,3,10),(0,9,4),(0,9,10),(0,5,0),(0,5,6),
    (0,11,0),(0,11,6),(1,1,4),(1,1,10),(1,7,4),
    (1,7,10),(1,3,0),(1,3,6),(1,9,0),(1,9,6),
    (1,5,2),(1,5,8),(1,11,2),(1,11,8)]
private def l1_1 : List Box :=
  [(2,1,0),(2,1,6),(2,7,0),(2,7,6),(2,3,2),
    (2,3,8),(2,9,2),(2,9,8),(2,5,4),(2,5,10),
    (2,11,4),(2,11,10),(3,1,2),(3,1,8),(3,7,2),
    (3,7,8),(3,3,4),(3,3,10),(3,9,4),(3,9,10),
    (3,5,0),(3,5,6),(3,11,0),(3,11,6)]
private def l1_2 : List Box :=
  [(4,1,4),(4,1,10),(4,7,4),(4,7,10),(4,3,0),
    (4,3,6),(4,9,0),(4,9,6),(4,5,2),(4,5,8),
    (4,11,2),(4,11,8),(5,1,0),(5,1,6),(5,7,0),
    (5,7,6),(5,3,2),(5,3,8),(5,9,2),(5,9,8),
    (5,5,4),(5,5,10),(5,11,4),(5,11,10)]
private def l1 : List Box := l1_0 ++ l1_1 ++ l1_2

private def l2 : List Box :=
  [(18,1,20),(24,55,32),(60,15,52),(114,21,40),(90,17,0),
    (18,47,42),(42,47,42),(109,37,40),(25,37,10),(31,55,4),
    (67,55,34),(13,15,6),(109,15,18),(7,57,54),(31,57,42),
    (13,29,38),(1,29,32),(103,59,38),(91,59,32),(80,25,18),
    (74,31,6),(98,51,26),(44,45,38),(14,17,46),(86,47,16),
    (39,25,26),(87,25,2),(99,25,20),(45,7,38),(117,7,2),
    (57,7,56),(9,15,4),(27,57,40),(87,29,0),(117,59,0),
    (76,25,4),(118,1,58),(70,31,52),(4,55,10),(94,51,48),
    (88,15,54),(40,45,0),(22,21,42),(34,47,26),(106,47,26),
    (23,25,30),(101,7,6),(101,15,26),(119,57,2),(65,29,40),
    (29,29,58),(35,59,40),(119,59,58)]

private def l3 : List Box :=
  [(7,1437,2874),(7,2877,1434),(7,4317,4314),(1447,1437,2874),(1447,2877,1434),
    (1447,4317,4314),(2887,1437,2874),(2887,2877,1434),(2887,4317,4314)]

private def l4 : List Box :=
  [(7,10077,20154),(7,20157,10074),(7,30237,30234),(10087,10077,20154),(10087,20157,10074),
    (10087,30237,30234),(20167,10077,20154),(20167,20157,10074),(20167,30237,30234)]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut0 : sweep true r0 l0 p0 = l1 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_0 : sweep true r1 l1_0 p1 =
    [(18,1,20),(24,55,32),(60,15,52),(114,21,40),(90,17,0),
    (18,47,42),(42,47,42),(109,37,40),(25,37,10),(31,55,4),
    (67,55,34),(13,15,6),(109,15,18),(7,57,54),(31,57,42),
    (13,29,38),(1,29,32),(103,59,38),(91,59,32)] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_1 : sweep true r1 l1_1 p1 =
    [(80,25,18),(74,31,6),(98,51,26),(44,45,38),(14,17,46),
    (86,47,16),(39,25,26),(87,25,2),(99,25,20),(45,7,38),
    (117,7,2),(57,7,56),(9,15,4),(27,57,40),(87,29,0),
    (117,59,0)] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_2 : sweep true r1 l1_2 p1 =
    [(76,25,4),(118,1,58),(70,31,52),(4,55,10),(94,51,48),
    (88,15,54),(40,45,0),(22,21,42),(34,47,26),(106,47,26),
    (23,25,30),(101,7,6),(101,15,26),(119,57,2),(65,29,40),
    (29,29,58),(35,59,40),(119,59,58)] := by decide +kernel

private theorem cut1 : sweep true r1 l1 p1 = l2 := by
  simp only [l1,sweep_append,cut1_0,cut1_1,cut1_2]
  rfl

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut2 : sweep true r2 l2 p2 = l3 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut3 : sweep true r3 l3 p3 = l4 := by decide +kernel

private theorem tail : l4.all (fun t => decide (actual true t ∈ survivors true)) = true := by
  decide +kernel

private theorem complete {t : Box} (h : accepts true t) :
    actual true (remainder t (period true,period true,period true)) ∈ survivors true := by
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
  exact of_decide_eq_true (List.all_eq_true.mp tail _ h4)

end D469

/-- The first coordinate uses the original exponent of π, including the
initial six powers used to enter the periodic part. -/
theorem restrict (s : Bool) {a b c : ℕ} {x y : ℤ} (ha : 36 ≤ a)
    (hc : Cong (modulus s) (-x,y,0)
      (mul s (mul s (pow s (pi s) a) (pow s (u s) b)) (pow s (v s) c)))
    (h8 : Sieve.Z s x y % 8 = 1) :
    (a%period s,b%period s,c%period s) ∈ survivors s := by
  have hh : accepts s (a-6,b,c) := by
    refine ⟨x,y,?_,h8⟩
    simp only [point,Nat.add_sub_of_le (show 6 ≤ a by omega)]
    exact hc
  have hv : actual s (remainder (a-6,b,c) (period s,period s,period s)) ∈ survivors s := by
    cases s
    · exact D229.complete hh
    · exact D469.complete hh
  simp only [actual,remainder,Nat.add_mod_mod,Nat.add_sub_of_le (show 6 ≤ a by omega)] at hv
  exact hv

end Erdos699I3.Hessian.Units.Triples
