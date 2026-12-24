module

public import Erdos699.CubicU837Sieve
import all Erdos699.CubicU837Sieve

/-!
# Restricting the unit exponents in the cubic order of discriminant 837

Only the vanishing third coordinate and the Hessian residue modulo eight
are used. All three exponents remain unbounded. The short lists in the proof
are intermediate certificates checked by the kernel.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U837.Triples
open Erdos699I3.Hessian.U837.Sieve

def modulus : ℕ := 64*3*25*97*769*641
def Z (x y : ℤ) : ℤ := Sieve.Z x y
def survivors : List Box :=
  [(9,3832,1276),(1929,1912,3196),(9,3832,3836),(1929,1912,1916)]

def period (m : ℕ) : Box :=
  if m=2 then (1,3,1) else
  if m=4 then (1,6,2) else
  if m=8 then (2,12,2) else
  if m=16 then (4,24,4) else
  if m=5 then (12,24,8) else
  if m=3 then (6,3,3) else
  if m=32 then (8,48,8) else
  if m=64 then (16,96,16) else
  if m=97 then (96,96,96) else
  if m=769 then (768,768,768) else
  if m=25 then (60,120,40) else
  if m=641 then (640,640,640) else (1,1,1)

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
private def p0 : Plan := [(2,1,3,1),(4,1,2,2),(8,2,2,1),(16,2,2,2),(5,3,1,2),
    (3,1,1,3),(32,2,2,1),(64,2,2,2),(97,2,1,2)]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem ok0 : legal r0 p0 = true := by decide +kernel
private def r1 : Box := (96,96,96)
private def p1 : Plan := [(769,8,8,8)]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem ok1 : legal r1 p1 = true := by decide +kernel
private def r2 : Box := (768,768,768)
private def p2 : Plan := [(25,5,5,5),(641,1,1,1)]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem ok2 : legal r2 p2 = true := by decide +kernel
private def r3 : Box := (3840,3840,3840)

private def l0 : List Box :=
  [(0,0,0)]

private def l1_0 : List Box :=
  [(51,40,28),(3,88,28),(51,40,92),(3,88,92),(75,22,62),
    (27,70,62)]
private def l1_1 : List Box :=
  [(75,22,94),(27,70,94),(47,4,65),(95,52,65),(71,34,59),
    (23,82,59)]
private def l1_2 : List Box :=
  [(39,22,31),(87,70,31),(39,22,95),(87,70,95),(71,22,47),
    (23,70,47)]
private def l1 : List Box := l1_0 ++ l1_1 ++ l1_2

private def l2 : List Box :=
  [(3,760,508),(99,664,604),(195,568,700),(291,472,28),(387,376,124),
    (483,280,220),(579,184,316),(675,88,412),(3,760,764),(99,664,92),
    (195,568,188),(291,472,284),(387,376,380),(483,280,476),(579,184,572),
    (675,88,668),(23,646,335),(119,550,431),(215,454,527),(311,358,623),
    (407,262,719),(503,166,47),(599,70,143),(695,742,239)]

private def l3 : List Box :=
  [(3,3832,1276),(1923,1912,3196),(3,3832,3836),(1923,1912,1916)]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut0 : sweep r0 l0 p0 = l1 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_0 : sweep r1 l1_0 p1 =
    [(3,760,508),(99,664,604),(195,568,700),(291,472,28),(387,376,124),
    (483,280,220),(579,184,316),(675,88,412),(3,760,764),(99,664,92),
    (195,568,188),(291,472,284),(387,376,380),(483,280,476),(579,184,572),
    (675,88,668)] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_1 : sweep r1 l1_1 p1 =
    [] := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut1_2 : sweep r1 l1_2 p1 =
    [(23,646,335),(119,550,431),(215,454,527),(311,358,623),(407,262,719),
    (503,166,47),(599,70,143),(695,742,239)] := by decide +kernel

private theorem cut1 : sweep r1 l1 p1 = l2 := by
  simp only [l1,sweep_append,cut1_0,cut1_1,cut1_2]
  rfl

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
private theorem cut2 : sweep r2 l2 p2 = l3 := by decide +kernel

private def actual (t : Box) : Box := ((6+t.1)%3840,t.2.1,t.2.2)

private theorem tail : l3.all (fun t => decide (actual t ∈ survivors)) = true := by
  decide +kernel

private theorem complete {t : Box} (h : accepts t) :
    actual (remainder t r3) ∈ survivors := by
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

/-- The first coordinate in the resulting list is the actual exponent of π,
including the initial six powers used to enter the periodic part. -/
theorem restrict {a b c : ℕ} {x y : ℤ} (ha : 36 ≤ a)
    (hc : Cong modulus (-x,y,0) (mul (mul (pow pi a) (pow u b)) (pow v c)))
    (h8 : Z x y % 8 = 1) :
    (a%3840,b%3840,c%3840) ∈ survivors := by
  have hh : accepts (a-6,b,c) := by
    refine ⟨x,y,?_,h8⟩
    simp only [point,Nat.add_sub_of_le (show 6 ≤ a by omega)]
    exact hc
  have hv := complete hh
  simp only [actual,remainder,r3,Nat.add_mod_mod,Nat.add_sub_of_le (show 6 ≤ a by omega)] at hv
  exact hv

end Erdos699I3.Hessian.U837.Triples
