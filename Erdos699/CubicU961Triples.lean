module

public import Erdos699.CubicU961Sieve
import all Erdos699.CubicU961Sieve

/-!
# Restricting the unit exponents in the cubic order of discriminant 961

Only the vanishing third coordinate and the Hessian residue modulo eight
are used. All three exponents remain unbounded. The short lists in the proof
are intermediate certificates checked by the kernel.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U961.Triples
open Erdos699I3.Hessian.U961.Sieve

def modulus : ℕ := 64*29*337*97*61*281*109*433*271
def Z (x y : ℤ) : ℤ := Sieve.Z x y
def survivors : List Box :=
  [(10,2,30237),(10,10082,20157),(10,20162,10077),(6,1,30239),(6,10081,20159),
    (6,20161,10079)]

def period (m : ℕ) : Box :=
  if m=8 then (2,2,2) else
  if m=16 then (4,4,4) else
  if m=32 then (8,8,8) else
  if m=29 then (28,28,28) else
  if m=337 then (336,84,84) else
  if m=97 then (48,96,96) else
  if m=64 then (16,16,16) else
  if m=61 then (60,60,60) else
  if m=281 then (280,140,140) else
  if m=109 then (108,108,108) else
  if m=433 then (144,432,432) else
  if m=271 then (135,270,270) else (1,1,1)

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
private def p0 : Plan := [(8,2,2,2),(16,2,2,2),(32,2,2,2)]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem ok0 : legal r0 p0 = true := by decide +kernel
private def r1 : Box := (8,8,8)
private def p1 : Plan := [(29,7,7,7),(337,6,3,3)]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem ok1 : legal r1 p1 = true := by decide +kernel
private def r2 : Box := (336,168,168)
private def p2 : Plan := [(97,1,4,4),(64,1,1,1)]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem ok2 : legal r2 p2 = true := by decide +kernel
private def r3 : Box := (336,672,672)
private def p3 : Plan := [(61,5,5,5),(281,1,1,1)]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem ok3 : legal r3 p3 = true := by decide +kernel
private def r4 : Box := (1680,3360,3360)
private def p4 : Plan := [(109,9,9,9),(433,1,1,1),(271,1,1,1)]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem ok4 : legal r4 p4 = true := by decide +kernel
private def r5 : Box := (15120,30240,30240)

private def l0 : List Box :=
  [(0,0,0)]

private def l1_0 : List Box :=
  [(0,0,1),(0,4,1)]
private def l1_1 : List Box :=
  [(4,0,1),(4,4,1)]
private def l1_2 : List Box :=
  [(0,2,5),(0,6,5)]
private def l1_3 : List Box :=
  [(4,2,5),(4,6,5)]
private def l1_4 : List Box :=
  [(2,0,1),(2,4,1)]
private def l1_5 : List Box :=
  [(6,0,1),(6,4,1)]
private def l1_6 : List Box :=
  [(2,2,5),(2,6,5)]
private def l1_7 : List Box :=
  [(6,2,5),(6,6,5)]
private def l1_8 : List Box :=
  [(0,1,7),(0,5,7)]
private def l1_9 : List Box :=
  [(4,1,7),(4,5,7)]
private def l1_10 : List Box :=
  [(0,3,3),(0,7,3)]
private def l1_11 : List Box :=
  [(4,3,3),(4,7,3)]
private def l1_12 : List Box :=
  [(2,1,7),(2,5,7)]
private def l1_13 : List Box :=
  [(6,1,7),(6,5,7)]
private def l1_14 : List Box :=
  [(2,3,3),(2,7,3)]
private def l1_15 : List Box :=
  [(6,3,3),(6,7,3)]
private def l1 : List Box := l1_0 ++ l1_1 ++ l1_2 ++ l1_3 ++ l1_4 ++ l1_5 ++ l1_6 ++ l1_7 ++ l1_8 ++ l1_9 ++ l1_10 ++ l1_11 ++ l1_12 ++ l1_13 ++ l1_14 ++ l1_15

private def l2 : List Box :=
  [(304,24,33),(304,80,145),(304,136,89),(304,52,89),(304,108,33),
    (304,164,145),(60,8,65),(60,64,9),(60,120,121),(332,0,1),
    (332,56,113),(332,112,57),(60,36,121),(60,92,65),(60,148,9),
    (332,28,57),(332,84,1),(332,140,113),(0,18,37),(0,74,149),
    (0,130,93),(0,46,93),(0,102,37),(0,158,149),(2,2,165),
    (2,58,109),(2,114,53),(2,30,53),(2,86,165),(2,142,109),
    (190,18,133),(190,74,77),(190,130,21),(190,46,21),(190,102,133),
    (190,158,77),(140,17,55),(140,73,167),(140,129,111),(332,1,167),
    (332,57,111),(332,113,55),(140,45,111),(140,101,55),(140,157,167),
    (332,29,55),(332,85,167),(332,141,111),(38,49,167),(38,105,111),
    (38,161,55),(94,49,167),(94,105,111),(94,161,55),(278,1,167),
    (278,57,111),(278,113,55),(334,1,167),(334,57,111),(334,113,55),
    (38,21,111),(38,77,55),(38,133,167),(94,21,111),(94,77,55),
    (94,133,167),(278,29,55),(278,85,167),(278,141,111),(334,29,55),
    (334,85,167),(334,141,111),(170,3,107),(170,59,51),(170,115,163),
    (314,19,163),(314,75,107),(314,131,51),(170,31,163),(170,87,107),
    (170,143,51),(314,47,51),(314,103,163),(314,159,107)]

private def l3 : List Box :=
  [(60,36,625),(60,260,401),(60,484,177),(332,28,561),(332,252,337),
    (332,476,113),(2,2,669),(2,226,445),(2,450,221),(94,385,671),
    (94,609,447),(94,161,223),(334,1,671),(334,225,447),(334,449,223),
    (38,357,615),(38,581,391),(38,133,167),(278,197,391),(278,421,167),
    (278,645,615)]

private def l4_0 : List Box :=
  [(1676,700,561),(1676,2940,1681),(1676,1820,2801),(2,2,3357),(2,2242,1117),
    (2,1122,2237)]
private def l4_1 : List Box :=
  [(1678,1,3359),(1678,2241,1119),(1678,1121,2239),(1046,1029,615),(1046,3269,1735),
    (1046,2149,2855)]
private def l4 : List Box := l4_0 ++ l4_1

private def l5 : List Box :=
  [(2,2,30237),(2,10082,20157),(2,20162,10077),(15118,1,30239),(15118,10081,20159),
    (15118,20161,10079)]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut0 : sweep r0 l0 p0 = l1 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_0 : sweep r1 l1_0 p1 =
    [(304,24,33),(304,80,145),(304,136,89),(304,52,89),(304,108,33),
    (304,164,145)] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_1 : sweep r1 l1_1 p1 =
    [(60,8,65),(60,64,9),(60,120,121),(332,0,1),(332,56,113),
    (332,112,57),(60,36,121),(60,92,65),(60,148,9),(332,28,57),
    (332,84,1),(332,140,113)] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_2 : sweep r1 l1_2 p1 =
    [(0,18,37),(0,74,149),(0,130,93),(0,46,93),(0,102,37),
    (0,158,149)] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_3 : sweep r1 l1_3 p1 =
    [] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_4 : sweep r1 l1_4 p1 =
    [] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_5 : sweep r1 l1_5 p1 =
    [] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_6 : sweep r1 l1_6 p1 =
    [(2,2,165),(2,58,109),(2,114,53),(2,30,53),(2,86,165),
    (2,142,109)] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_7 : sweep r1 l1_7 p1 =
    [(190,18,133),(190,74,77),(190,130,21),(190,46,21),(190,102,133),
    (190,158,77)] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_8 : sweep r1 l1_8 p1 =
    [] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_9 : sweep r1 l1_9 p1 =
    [(140,17,55),(140,73,167),(140,129,111),(332,1,167),(332,57,111),
    (332,113,55),(140,45,111),(140,101,55),(140,157,167),(332,29,55),
    (332,85,167),(332,141,111)] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_10 : sweep r1 l1_10 p1 =
    [] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_11 : sweep r1 l1_11 p1 =
    [] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_12 : sweep r1 l1_12 p1 =
    [] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_13 : sweep r1 l1_13 p1 =
    [(38,49,167),(38,105,111),(38,161,55),(94,49,167),(94,105,111),
    (94,161,55),(278,1,167),(278,57,111),(278,113,55),(334,1,167),
    (334,57,111),(334,113,55),(38,21,111),(38,77,55),(38,133,167),
    (94,21,111),(94,77,55),(94,133,167),(278,29,55),(278,85,167),
    (278,141,111),(334,29,55),(334,85,167),(334,141,111)] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_14 : sweep r1 l1_14 p1 =
    [(170,3,107),(170,59,51),(170,115,163),(314,19,163),(314,75,107),
    (314,131,51),(170,31,163),(170,87,107),(170,143,51),(314,47,51),
    (314,103,163),(314,159,107)] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_15 : sweep r1 l1_15 p1 =
    [] := by decide +kernel

private theorem cut1 : sweep r1 l1 p1 = l2 := by
  simp only [l1,sweep_append,cut1_0,cut1_1,cut1_2,cut1_3,cut1_4,cut1_5,cut1_6,cut1_7,cut1_8,cut1_9,cut1_10,cut1_11,cut1_12,cut1_13,cut1_14,cut1_15]
  rfl

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut2 : sweep r2 l2 p2 = l3 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut3 : sweep r3 l3 p3 = l4 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut4_0 : sweep r4 l4_0 p4 =
    [(2,2,30237),(2,10082,20157),(2,20162,10077)] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut4_1 : sweep r4 l4_1 p4 =
    [(15118,1,30239),(15118,10081,20159),(15118,20161,10079)] := by decide +kernel

private theorem cut4 : sweep r4 l4 p4 = l5 := by
  simp only [l4,sweep_append,cut4_0,cut4_1]
  rfl

private def actual (t : Box) : Box := ((8+t.1)%15120,t.2.1,t.2.2)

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
including the initial eight powers used to enter the periodic part. -/
theorem restrict {a b c : ℕ} {x y : ℤ} (ha : 35 ≤ a)
    (hc : Cong modulus (-x,y,0) (mul (mul (pow pi a) (pow u b)) (pow v c)))
    (h8 : Z x y % 8 = 1) :
    (a%15120,b%30240,c%30240) ∈ survivors := by
  have hh : accepts (a-8,b,c) := by
    refine ⟨x,y,?_,h8⟩
    simp only [point,Nat.add_sub_of_le (show 8 ≤ a by omega)]
    exact hc
  have hv := complete hh
  simp only [actual,remainder,r5,Nat.add_mod_mod,Nat.add_sub_of_le (show 8 ≤ a by omega)] at hv
  exact hv

end Erdos699I3.Hessian.U961.Triples
