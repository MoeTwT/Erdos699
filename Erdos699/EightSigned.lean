module

public import Erdos699.EightInterpolation
import all Erdos699.NineJet
import all Erdos699.FourteenJet
import all Erdos699.SevenJetPack
import all Erdos699.SevenTaylor
import all Erdos699.SevenJetModel
import all Erdos699.SevenJetDenseWide

/-!
# Interpolation using differences of two nonnegative tables

Equality of two packed evaluations certifies equality of all jets below
the required order. The absolute difference then gives a bounded
divisibility witness whenever the two evaluations differ.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Signed
open Erdos699.Seven Erdos699.Seven.Jet Erdos699.Seven.Jet.Pack Finset
open Fourteen.Interpolation Nine.Interpolation

set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

abbrev Table := List (List ℕ)

private theorem recover_diff {L R : List Term} {a b : ℤ} {D r : ℕ} {B : ℤ}
    (hl : degree L D) (hr : degree R D) (hb : B ≠ 0)
    (hw : (weight L + weight R) * 14^D < B.natAbs)
    (ha : a.natAbs ≤ 13) (hc : b.natAbs ≤ 13)
    (hp : B^(r*r) ∣ evaluate L (B^r+a) (B^(r+1)+b) -
      evaluate R (B^r+a) (B^(r+1)+b)) (i j : ℕ) (hi : i+j < r) :
    jet L a b i j = jet R a b i j := by
  have hl' : degree L (D+r) := fun w h => (hl w h).trans (Nat.le_add_right _ _)
  have hr' : degree R (D+r) := fun w h => (hr w h).trans (Nat.le_add_right _ _)
  let S := range (D+r+1) ×ˢ range (D+r+1)
  let f := fun z : ℕ × ℕ => jet L a b z.1 z.2 - jet R a b z.1 z.2
  have hs : B^(r*r) ∣ ∑ z ∈ S, f z * B^(slot r z) := by
    rw [expansion hl',expansion hr'] at hp
    unfold S
    rw [sum_product]
    have hid (u v : ℕ) : B^(r*(u+v)+v) = (B^r)^u * (B^(r+1))^v := by
      rw [←pow_mul, ←pow_mul, ←pow_add]
      congr 1
      ring
    simp only [f, slot, hid, sub_mul, sum_sub_distrib]
    exact hp
  have he (z : ℕ × ℕ) : (f z).natAbs < B.natAbs := by
    rw [add_mul] at hw
    exact (Int.natAbs_sub_le _ _).trans_lt
      ((Nat.add_le_add (Fourteen.Interpolation.jet_le hl ha hc _ _)
        (Fourteen.Interpolation.jet_le hr ha hc _ _)).trans_lt hw)
  exact sub_eq_zero.mp (unpack hb he hs (i,j)
    (mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),mem_range.mpr (by dsimp; omega)⟩)
    (small_slot.mpr hi))

def Agree (L R : Table) (s t r : ℕ) : Prop :=
  ∀ i j : ℕ, i+j < r →
    jet (terms L) ((s:ℤ)-8) ((t:ℤ)-s) i j = jet (terms R) ((s:ℤ)-8) ((t:ℤ)-s) i j

private theorem valid_diff {L R : Table} {D h r s t : ℕ}
    (hl : degree (terms L) D) (hr : degree (terms R) D)
    (hw : (weight (terms L) + weight (terms R)) * 14^D < 2^h)
    (hst : s+t < 8) (hh : 4 ≤ h)
    (hp : Dense.widePack L h r s t 0 = Dense.widePack R h r s t 0) :
    Agree L R s t r := by
  intro i j hij
  have hpos : 0 < r := by omega
  have ha : 16 ≤ 2^((h+1)*r) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (hh.trans ((Nat.le_succ _).trans
      (Nat.le_mul_of_pos_right _ hpos)))
  have hd : 16 ≤ 2^((h+1)*(r+1)) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (hh.trans ((Nat.le_succ _).trans
      (Nat.le_mul_of_pos_right _ (by omega))))
  have aux (V : Table) (hdg : degree (terms V) D)
      (hb : weight (terms V) ≤ weight (terms L) + weight (terms R)) :=
    Nine.Interpolation.dense_mod (r:=r) hdg
      ((Nat.mul_le_mul hb (Nat.pow_le_pow_left (by decide : 9 ≤ 14) D)).trans_lt hw)
      (by omega : s+t < 9) (by omega)
  rw [Dense.widePack_eq,Dense.widePack_eq] at hp
  have hlm := aux L hl (Nat.le_add_right _ _)
  have hrm := aux R hr (Nat.le_add_left _ _)
  rw [hp] at hlm
  have he := Nat.modEq_iff_dvd.mp (hrm.symm.trans hlm)
  rw [horner_eval,horner_eval,cast_eval (by omega) (by omega),
    cast_eval (by omega) (by omega)] at he
  let B : ℤ := ↑((2:ℕ)^(h+1))
  have hx : ((↑(2^((h+1)*r)-(8-s)+8 : ℕ) : ℤ)-8) = B^r+((s:ℤ)-8) := by
    dsimp only [B]
    rw [← Nat.cast_pow, ← pow_mul]
    omega
  have hy : ((↑(2^((h+1)*(r+1))+(t-s)-(s-t)+8 : ℕ) : ℤ)-8) =
      B^(r+1)+((t:ℤ)-s) := by
    dsimp only [B]
    rw [← Nat.cast_pow, ← pow_mul]
    omega
  have hm : (↑((2:ℕ)^((h+1)*r*r)) : ℤ) = B^(r*r) := by
    dsimp only [B]
    rw [← Nat.cast_pow, ← pow_mul, Nat.mul_assoc]
  rw [hx,hy,hm] at he
  apply recover_diff hl hr (by dsimp [B]; positivity) _ (by omega) (by omega) he i j hij
  simpa only [B, Int.natAbs_natCast] using hw.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ h))

private theorem divides_diff {L R : Table} {D x y s t q r : ℕ}
    (hl : degree (terms L) D) (hr : degree (terms R) D)
    (hx : 8 ≤ x) (hxy : x ≤ y) (hs : s ≡ x [MOD q]) (ht : t ≡ y [MOD q])
    (hv : Agree L R s t r) :
    q^r ∣ ((horner L (x-8) (y-x) : ℤ) - horner R (x-8) (y-x)).natAbs := by
  have hxq := Nat.modEq_iff_dvd.mp hs
  have hyq := Nat.modEq_iff_dvd.mp ht
  have hdq : (q:ℤ) ∣ ((y:ℤ)-x)-(t-s) := by
    rw [show ((y:ℤ)-x)-(t-s) = ((y:ℤ)-t)-(x-s) by ring]
    exact dvd_sub hyq hxq
  rw [← Int.natCast_dvd_natCast, Int.natCast_natAbs, dvd_abs, Nat.cast_pow,
    horner_eval, horner_eval, Nat.sub_add_cancel hx, cast_eval hx (by omega),cast_eval hx (by omega),
    show (x:ℤ)-8 = (x-s : ℤ)+(s-8) by ring,
    show (↑(y-x+8 : ℕ):ℤ)-8 = ((y:ℤ)-x-(t-s))+(t-s) by omega,
    expansion hl, expansion hr, ← sum_sub_distrib]
  apply dvd_sum
  intro i _
  rw [← sum_sub_distrib]
  apply dvd_sum
  intro j _
  rw [← sub_mul]
  by_cases h : i+j < r
  · rw [hv i j h, sub_self, zero_mul]
    exact dvd_zero _
  apply dvd_mul_of_dvd_right
  apply (pow_dvd_pow (q:ℤ) (by omega : r ≤ i+j)).trans
  rw [pow_add]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd hxq _) (pow_dvd_pow_of_dvd hdq _)

noncomputable def testRow (L R : Table) (h : ℕ) (m axis : ℕ → ℕ) (s : ℕ) : Bool :=
  (List.range (8-s)).all fun t =>
    let r := m (s+t) - (axis s + axis t)
    decide (r = 0) || decide (Dense.widePack L h r s t 0 = Dense.widePack R h r s t 0)

def Good (L R : Table) (D B : ℕ) (m axis : ℕ → ℕ) : Prop :=
  degree (terms L) D ∧ degree (terms R) D ∧
    weight (terms L) + weight (terms R) ≤ 2^B ∧
    ∀ s t, s+t < 8 → Agree L R s t (m (s+t) - (axis s + axis t))

theorem check {L R : Table} {D B h : ℕ} {m axis : ℕ → ℕ}
    (hl : fits D L = true) (hr : fits D R = true)
    (hw : Nine.Interpolation.total L + Nine.Interpolation.total R ≤ 2^B)
    (hh : 4 ≤ h) (hb : 2^B * 14^D < 2^h)
    (ht : ∀ s, s < 8 → testRow L R h m axis s = true) : Good L R D B m axis := by
  have dl := Nine.Interpolation.fitsDegree hl
  have dr := Nine.Interpolation.fitsDegree hr
  have hwt : weight (terms L) + weight (terms R) ≤ 2^B := by
    rw [Nine.Interpolation.sumWeight, Nine.Interpolation.sumWeight]
    exact hw
  refine ⟨dl,dr,hwt,?_⟩
  intro s t hst
  have hs := ht s (by omega)
  simp only [testRow,List.all_eq_true,List.mem_range] at hs
  have hu := hs t (by omega)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hu
  rcases hu with hz|hz
  · intro i j hij
    omega
  exact valid_diff dl dr ((Nat.mul_le_mul_right _ hwt).trans_lt hb) hst hh hz

theorem witness {L R : Table} {n j D B A : ℕ} {m axis : ℕ → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (ha : ∑ s ∈ range 8, axis s = A)
    (hg : Good L R D B m axis)
    (hne : horner L (j-8) (n-j-j) ≠ horner R (j-8) (n-j-j)) :
    ∃ F : ℕ, 0 < F ∧ F ≤ 2^B * n^(A+A+D) ∧ Covers j (n-j) F m := by
  obtain ⟨dl,dr,hwt,hv⟩ := hg
  let G := ((horner L (j-8) (n-j-j) : ℤ) - horner R (j-8) (n-j-j)).natAbs
  have hG : 0 < G := by
    unfold G
    omega
  have hu (T : Table) (ht : degree (terms T) D) :
      horner T (j-8) (n-j-j) ≤ weight (terms T) * n^D := by
    rw [horner_eval, Nat.sub_add_cancel (by omega : 8 ≤ j)]
    exact upper ht (by omega) (by omega) (by omega)
  have hgn : G ≤ 2^B * n^D := by
    apply le_trans _ (Nat.mul_le_mul_right _ hwt)
    rw [add_mul]
    exact (Int.natAbs_sub_le _ _).trans (by
      rw [Int.natAbs_natCast,Int.natAbs_natCast]
      exact Nat.add_le_add (hu L dl) (hu R dr))
  let F := block j axis * block (n-j) axis * G
  have hF : 0 < F :=
    Nat.mul_pos (Nat.mul_pos (block_pos (by omega) _) (block_pos (by omega) _)) hG
  have hbound : F ≤ 2^B * n^(A+A+D) := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul (block_upper (by omega : j ≤ n) ha)
      (block_upper (Nat.sub_le n j) ha)) hgn).trans_eq
    rw [pow_add, pow_add]
    exact (show ∀ a b c : ℕ, a*a*(b*c) = b*(a*a*c) by intros; ring) _ _ _
  refine ⟨F,hF,hbound,?_⟩
  intro s t q hst hs ht
  have hd := divides_diff dl dr (by omega : 8 ≤ j) (by omega : j ≤ n-j) hs ht (hv s t hst)
  apply (pow_dvd_pow q (by omega : m (s+t) ≤ axis s + axis t +
    (m (s+t) - (axis s + axis t)))).trans
  rw [pow_add,pow_add]
  exact mul_dvd_mul (mul_dvd_mul (block_dvd (by omega) hs axis)
    (block_dvd (by omega) ht axis)) hd

end Erdos699.Peaks.Eight.Signed
