module

public import Erdos699.EightSymmetricHorner
public import Erdos699.EightSymmetricChunks
public import Erdos699.EightEarlyBezout
import all Erdos699.EightSigned
import all Erdos699.NineJet
import all Erdos699.FourteenJet
import all Erdos699.SevenJetPack
import all Erdos699.SevenTaylor
import all Erdos699.SevenJetModel
import all Erdos699.SevenJetDense

/-!
# Interpolation with identical coordinates

The polynomial is evaluated at j−8 and n−j−8. Symmetry of the two
nonnegative tables lets us check only the points with s ≤ t.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Symmetric
open Erdos699.Seven Erdos699.Seven.Jet Erdos699.Seven.Jet.Pack Finset
open Fourteen.Interpolation Nine.Interpolation
open Signed (Table)
open Nodes

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

private theorem mod_at {L : List (List ℕ)} {D h r s t : ℕ}
    (hd : degree (terms L) D) (hw : weight (terms L) * 9^D < 2^h)
    (hh : 3 ≤ h) :
    pack L h r s t 0 ≡
      horner L (2^((h+1)*r)-(8-s)) (2^((h+1)*(r+1))-(8-t))
        [MOD 2^((h+1)*r*r)] := by
  have hr (a : List ℕ) (ha : a ∈ L) :
      degree (terms [a]) D ∧ weight (terms [a]) * 9^D < 2^h := by
    obtain ⟨hd',hw'⟩ := Dense.row_bound hd ha
    exact ⟨hd',(Nat.mul_le_mul_right _ hw').trans_lt hw⟩
  clear hd hw
  induction L with
  | nil => exact Nat.ModEq.refl _
  | cons a L ih =>
    have ha := hr a (List.mem_cons_self)
    have hl := ih fun b hb => hr b (List.mem_cons_of_mem _ hb)
    simp only [pack, horner, List.foldr_cons] at hl ⊢
    apply (Pack.step_mod _ _ _ _ _ _).trans
    rw [Nat.add_zero]
    have hrow := Nine.Interpolation.compact_mod (r:=r) (s:=8-t) (t:=0) ha.1 ha.2 (by omega) hh
    simp only [Nat.zero_sub, Nat.add_zero, Nat.sub_zero] at hrow
    exact (hl.mul_left _).add hrow

def Agree (L R : Table) (s t r : ℕ) : Prop :=
  ∀ i j : ℕ, i+j < r →
    jet (terms L) ((s:ℤ)-8) ((t:ℤ)-8) i j = jet (terms R) ((s:ℤ)-8) ((t:ℤ)-8) i j

private theorem valid_diff {L R : Table} {D h r s t : ℕ}
    (hl : degree (terms L) D) (hr : degree (terms R) D)
    (hw : (weight (terms L) + weight (terms R)) * 14^D < 2^h)
    (hst : s+t < 8) (hh : 4 ≤ h)
    (hp : Nodes.widePack L h r s t 0 = Nodes.widePack R h r s t 0) :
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
    mod_at (r:=r) (s:=s) (t:=t) hdg
      ((Nat.mul_le_mul hb (Nat.pow_le_pow_left (by decide : 9 ≤ 14) D)).trans_lt hw)
      (by omega)
  rw [Nodes.widePack_eq,Nodes.widePack_eq] at hp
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
  have hy : ((↑(2^((h+1)*(r+1))-(8-t)+8 : ℕ) : ℤ)-8) =
      B^(r+1)+((t:ℤ)-8) := by
    dsimp only [B]
    rw [← Nat.cast_pow, ← pow_mul]
    omega
  have hm : (↑((2:ℕ)^((h+1)*r*r)) : ℤ) = B^(r*r) := by
    dsimp only [B]
    rw [← Nat.cast_pow, ← pow_mul, Nat.mul_assoc]
  rw [hx,hy,hm] at he
  apply Signed.recover_diff hl hr (by dsimp [B]; positivity) _ (by omega) (by omega) he i j hij
  simpa only [B, Int.natAbs_natCast] using hw.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ h))

private theorem divides_diff {L R : Table} {D x y s t q r : ℕ}
    (hl : degree (terms L) D) (hr : degree (terms R) D)
    (hx : 8 ≤ x) (hy : 8 ≤ y) (hs : s ≡ x [MOD q]) (ht : t ≡ y [MOD q])
    (hv : Agree L R s t r) :
    q^r ∣ ((horner L (x-8) (y-8) : ℤ) - horner R (x-8) (y-8)).natAbs := by
  have hxq := Nat.modEq_iff_dvd.mp hs
  have hyq := Nat.modEq_iff_dvd.mp ht
  rw [← Int.natCast_dvd_natCast, Int.natCast_natAbs, dvd_abs, Nat.cast_pow,
    horner_eval, horner_eval, Nat.sub_add_cancel hx, Nat.sub_add_cancel hy, cast_eval hx hy, cast_eval hx hy,
    show (x:ℤ)-8 = (x-s : ℤ)+(s-8) by ring,
    show (y:ℤ)-8 = (y-t : ℤ)+(t-8) by ring,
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
  exact mul_dvd_mul (pow_dvd_pow_of_dvd hxq _) (pow_dvd_pow_of_dvd hyq _)

def Row (L R : Table) (h : ℕ) (m axis : ℕ → ℕ) (s : ℕ) : Prop :=
  ∀ t, s ≤ t → s+t < 8 →
    let r := m (s+t) - (axis s + axis t)
    r = 0 ∨ Nodes.widePack L h r s t 0 = Nodes.widePack R h r s t 0

def Good (L R : Table) (D B : ℕ) (m axis : ℕ → ℕ) : Prop :=
  degree (terms L) D ∧ degree (terms R) D ∧
    weight (terms L) + weight (terms R) ≤ 2^B ∧
    test L.length L = true ∧ test R.length R = true ∧
    ∀ s t, s ≤ t → s+t < 8 → Agree L R s t (m (s+t) - (axis s + axis t))

theorem check {L R : Table} {D B h : ℕ} {m axis : ℕ → ℕ}
    (hl : fits D L = true) (hr : fits D R = true)
    (hw : Nine.Interpolation.total L + Nine.Interpolation.total R ≤ 2^B)
    (hh : 4 ≤ h) (hb : 2^B * 14^D < 2^h)
    (hL : test L.length L = true) (hR : test R.length R = true)
    (ht : ∀ s, s < 4 → Row L R h m axis s) : Good L R D B m axis := by
  have dl := Nine.Interpolation.fitsDegree hl
  have dr := Nine.Interpolation.fitsDegree hr
  have hwt : weight (terms L) + weight (terms R) ≤ 2^B := by
    rw [Nine.Interpolation.sumWeight, Nine.Interpolation.sumWeight]
    exact hw
  refine ⟨dl,dr,hwt,hL,hR,?_⟩
  intro s t hle hst
  have hu := ht s (by omega) t hle hst
  rcases hu with hz|hz
  · intro i j hij
    omega
  exact valid_diff dl dr ((Nat.mul_le_mul_right _ hwt).trans_lt hb) hst hh hz

theorem witness {L R : Table} {n j D B A : ℕ} {m axis : ℕ → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (ha : ∑ s ∈ range 8, axis s = A)
    (hg : Good L R D B m axis)
    (hne : horner L (j-8) (n-j-8) ≠ horner R (j-8) (n-j-8)) :
    ∃ F : ℕ, 0 < F ∧ F ≤ 2^B * n^(A+A+D) ∧ Covers j (n-j) F m := by
  obtain ⟨dl,dr,hwt,hL,hR,hv⟩ := hg
  let G := ((horner L (j-8) (n-j-8) : ℤ) - horner R (j-8) (n-j-8)).natAbs
  have hG : 0 < G := by
    unfold G
    omega
  have hu (T : Table) (ht : degree (terms T) D) :
      horner T (j-8) (n-j-8) ≤ weight (terms T) * n^D := by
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
  have hd : q^(m (s+t) - (axis s + axis t)) ∣ G := by
    unfold G
    rcases le_total s t with h|h
    · exact divides_diff dl dr (by omega) (by omega) hs ht (hv s t h hst)
    rw [swap hL, swap hR, Nat.add_comm s t, Nat.add_comm (axis s) (axis t)]
    exact divides_diff dl dr (by omega) (by omega) ht hs (hv t s h (by omega))
  apply (pow_dvd_pow q (by omega : m (s+t) ≤ axis s + axis t +
    (m (s+t) - (axis s + axis t)))).trans
  rw [pow_add,pow_add]
  exact mul_dvd_mul (mul_dvd_mul (block_dvd (by omega) hs axis)
    (block_dvd (by omega) ht axis)) hd

open Homogeneous

theorem checkPair {L R P Q : Signed.Table} {U V : Form} {W : Terms}
    {n j D E B A h N : ℕ} {m axis : ℕ → ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hn : 2^N ≤ n) (ha : ∑ s ∈ Finset.range 8, axis s = A)
    (hf : Good L R D B m axis) (hg : Good P Q D B m axis)
    (hd : 0 < D) (hh : h+4 ≤ N)
    (hu : U.hom E) (hv : V.hom E) (hw : pureDegree W (D+E))
    (hb : 2^B * U.size + 2^B * V.size + (target W (D+E)).size < 2^h)
    (he : ((tables L R).lead D).val (2^h) 1 * U.val (2^h) 1 +
          ((tables P Q).lead D).val (2^h) 1 * V.val (2^h) 1 =
      (target W (D+E)).val (2^h) 1) :
    ∃ F : ℕ, 0 < F ∧ F ≤ 2^B * n^(A+A+D) ∧ Covers j (n-j) F m := by
  have ht : (tables L R).size * U.size + (tables P Q).size * V.size +
      (target W (D+E)).size < 2^h := by
    apply Nat.lt_of_le_of_lt _ hb
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_right _ hf.2.2.1) (Nat.mul_le_mul_right _ hg.2.2.1)) _
  have hx : 2^h ≤ max (j-8) (n-j-8) := by
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    rw [pow_add] at h'
    have hy : 0 < 2^h := pow_pos (by decide) _
    have hz : (2:ℕ)^4 = 16 := by decide
    rw [hz] at h'
    have h0 := h'.trans hn
    clear h' hn
    omega
  have hne := nonzero (F:=tables L R) (G:=tables P Q) ⟨hf.1,hf.2.1⟩ ⟨hg.1,hg.2.1⟩
    hd hu hv hw ht he hx
  rcases hne with h|h
  · apply witness hij hj ha hf
    rw [horner_eval,horner_eval]
    intro e
    exact h (sub_eq_zero.mpr (congrArg Nat.cast e))
  apply witness hij hj ha hg
  rw [horner_eval,horner_eval]
  intro e
  exact h (sub_eq_zero.mpr (congrArg Nat.cast e))

end Erdos699.Peaks.Eight.Symmetric
