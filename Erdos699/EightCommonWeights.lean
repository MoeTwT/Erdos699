module

public import Erdos699.EightCommonProfiles
public import Erdos699.EightReverseSevenBounds
public import Erdos699.EightSquareWeights
public import Erdos699.EightEarlyFlip1026Part1
public import Erdos699.EightEarlyFlip2160Part2
public import Erdos699.EightEarlyFlip4201Part2
public import Erdos699.EightEarlyFlip4201Part3
public import Erdos699.EightEarlyFlip4201Part6
public import Erdos699.EightJoint0134Part1
public import Erdos699.EightJoint7120Part1
import all Erdos699.EightEarlyFlip1026Part1
import all Erdos699.EightEarlyFlip2160Part2
import all Erdos699.EightEarlyFlip4201Part2
import all Erdos699.EightEarlyFlip4201Part3
import all Erdos699.EightEarlyFlip4201Part6
import all Erdos699.EightJoint0134Part1
import all Erdos699.EightJoint7120Part1

/-!
# Weighted lower bounds from the positions 2,0,6,1 and 2,0,7,1

The coefficient of the power of two here allows the full cofactor
of n-2 to be charged in the signed cyclic inequality. The remaining
gain then concerns the two consecutive factors n and n-1.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.CommonPeaks
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

open Flip4201.Part2 in
private theorem more57 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut29.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 463510 + min (low 9 1000000 n 7) 890067 < 1353057 :=
    Twins.estimate hn.large hn.hn14 r29 numeric29 common29
  clear hn
  simp only [cut29, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

open Flip4201.Part2 in
private theorem more61 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut30.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 529792 + min (low 9 1000000 n 7) 889655 < 1413742 :=
    Twins.estimate hn.large hn.hn14 r30 numeric30 common30
  clear hn
  simp only [cut30, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

open Flip4201.Part3 in
private theorem more70 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut41.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 570096 + min (low 9 1000000 n 7) 849580 < 1413453 :=
    Twins.estimate hn.large hn.hn14 r41 numeric41 common41
  clear hn
  simp only [cut41, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

open Flip1026.Part1 in
private theorem more83 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut17.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 794291 + min (low 9 1000000 n 7) 693584 < 1474433 :=
    Twins.estimate hn.large hn.hn14 r17 numeric17 common17
  clear hn
  simp only [cut17, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

open Flip4201.Part3 in
private theorem more89 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut43.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 845624 + min (low 9 1000000 n 7) 645734 < 1473268 :=
    Twins.estimate hn.large hn.hn14 r43 numeric43 common43
  clear hn
  simp only [cut43, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

open Flip4201.Part6 in
private theorem more92 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut79.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 890915 + min (low 9 1000000 n 7) 591685 < 1480600 :=
    Twins.estimate hn.large hn.hn14 r79 numeric79 common79
  clear hn
  simp only [cut79, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

open Joint0134.Part1 in
private theorem more78 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut17.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 736338 + min (low 9 1000000 n 7) 704804 < 1439834 :=
    Twins.estimate hn.large hn.hn14 r17 numeric17 common17
  clear hn
  simp only [cut17, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

open Joint7120.Part1 in
private theorem more124 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut25.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 852278 + min (low 9 1000000 n 3) 598881 < 1451119 :=
    Twins.estimate hn.large hn.hn14 r25 numeric25 common25
  clear hn
  simp only [cut25, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

open Flip2160.Part2 in
private theorem more134 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut29.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 779919 + min (low 9 1000000 n 3) 662514 < 1433770 :=
    Twins.estimate hn.large hn.hn14 r29 numeric29 common29
  clear hn
  simp only [cut29, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

def combined : List Combine.Row := ReverseSeven.family ++ [
  Flip4201.Part2.cut29,
  Flip4201.Part2.cut30,
  Flip4201.Part3.cut41,
  Flip1026.Part1.cut17,
  Flip4201.Part3.cut43,
  Flip4201.Part6.cut79,
  Joint0134.Part1.cut17,
  Joint7120.Part1.cut25,
  Flip2160.Part2.cut29,
  ⟨⟨1,1,0,1⟩,⟨659049,835656,0,769679⟩,2262552⟩,
  ⟨⟨1,1,0,1⟩,⟨629369,931026,0,746010⟩,2299793⟩,
  ⟨⟨1,1,0,1⟩,⟨628819,930213,0,745358⟩,2298658⟩,
  ⟨⟨1,1,0,1⟩,⟨615383,932012,0,748627⟩,2292507⟩,
  ⟨⟨1,1,0,1⟩,⟨615033,931481,0,748201⟩,2291771⟩,
  ⟨⟨1,1,0,1⟩,⟨613286,928836,0,746077⟩,2288103⟩,
  ⟨⟨1,1,0,1⟩,⟨579999,836860,0,853435⟩,2260272⟩,
  ⟨⟨1,1,0,1⟩,⟨510724,958424,0,825861⟩,2271700⟩]

theorem combined_valid {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    ProductTree.Valid combined (levels n) := by
  have hn9 := (show 9 ≤ 14 by decide).trans hn.hn14
  unfold ProductTree.Valid combined
  rw [List.forall_mem_append]
  refine ⟨ReverseSeven.family_valid hn, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨more57 hn,
    more61 hn,
    more70 hn,
    more83 hn,
    more89 hn,
    more92 hn,
    more78 hn,
    more124 hn,
    more134 hn,
    by simpa only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
      min_self, Nat.add_zero] using cut0 hn.large hn9,
    by simpa only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
      min_self, Nat.add_zero] using cut1 hn.large hn9,
    by simpa only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
      min_self, Nat.add_zero] using cut2 hn.large hn9,
    by simpa only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
      min_self, Nat.add_zero] using cut3 hn.large hn9,
    by simpa only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
      min_self, Nat.add_zero] using cut4 hn.large hn9,
    by simpa only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
      min_self, Nat.add_zero] using cut5 hn.large hn9,
    by simpa only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
      min_self, Nat.add_zero] using first hn.large hn9,
    by simpa only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
      min_self, Nat.add_zero] using second hn.large hn9, fun _ => trivial⟩

private def pair6Tree : ProductTree.Branch :=
  (.cut 34 ⟨0,0,632300,749366⟩
    (.tip 1 [])
    (.tip 1 [])
    (.cut 61 ⟨0,0,463510,889548⟩
      (.tip 1 [])
      (.tip 1 [])
      (.cut 58 ⟨0,874172,0,901392⟩
        (.tip 1 [])
        (.cut 56 ⟨0,0,423497,924815⟩
          (.tip 1 [])
          (.tip 1 [])
          (.cut 35 ⟨0,0,385548,966364⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(195,35),(15,58),(10,5)])
            (.tip 1 [(195,35),(15,58),(10,50)]))
          (.tip 1 [(195,56),(15,58),(10,50)]))
        (.tip 1 [])
        (.cut 20 ⟨0,890213,0,835254⟩
          (.tip 1 [])
          (.tip 1 [(195,61),(15,58),(10,50)])
          (.tip 1 [])
          (.tip 1 [(95,53),(10,29)])))
      (.cut 32 ⟨0,827436,539416,0⟩
        (.tip 1 [])
        (.cut 63 ⟨0,0,570096,843358⟩
          (.tip 1 [])
          (.tip 1 [])
          (.cut 3 ⟨490947,391918,0,857519⟩
            (.cut 62 ⟨0,0,529792,883951⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(195,62),(10,47)])
              (.cut 31 ⟨0,820119,560871,0⟩
                (.tip 1 [])
                (.tip 1 [(195,63),(10,4)])
                (.tip 1 [(110,62),(85,31),(10,4)])
                (.tip 1 [])))
            (.tip 1 [(195,63),(10,43)])
            (.tip 1 [])
            (.tip 1 [(195,63),(10,50)]))
          (.cut 46 ⟨586590,469553,0,804865⟩
            (.cut 51 ⟨0,801143,585606,0⟩
              (.tip 1 [])
              (.cut 2 ⟨533356,429196,0,836233⟩
                (.tip 1 [(195,34),(10,2)])
                (.tip 1 [(195,34),(10,2)])
                (.tip 1 [])
                (.tip 1 [(195,34),(10,2)]))
              (.tip 1 [(110,63),(85,40),(10,2)])
              (.tip 1 []))
            (.tip 1 [(195,34),(10,43)])
            (.tip 1 [])
            (.tip 1 [(195,34),(10,50)])))
        (.cut 55 ⟨0,899803,448681,0⟩
          (.tip 1 [])
          (.cut 3 ⟨490954,391918,0,857519⟩
            (.cut 33 ⟨0,863820,509789,0⟩
              (.tip 1 [])
              (.tip 1 [(195,62),(10,47)])
              (.tip 1 [(110,61),(85,33),(10,47)])
              (.tip 1 []))
            (.tip 1 [(195,62),(10,43)])
            (.tip 1 [])
            (.cut 33 ⟨0,863820,509789,0⟩
              (.tip 1 [])
              (.tip 1 [(85,32),(10,50)])
              (.tip 1 [(85,33),(10,50)])
              (.tip 1 [])))
          (.tip 1 [(95,53),(10,29)])
          (.tip 1 []))
        (.tip 1 [])))
    (.cut 14 ⟨0,701052,722469,0⟩
      (.tip 1 [])
      (.cut 65 ⟨0,0,845624,627645⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 67 ⟨0,0,736338,703497⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(195,67),(10,50)])
          (.cut 64 ⟨0,0,794291,680143⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(195,64),(10,50)])
            (.tip 1 [(195,65),(10,50)])))
        (.cut 68 ⟨0,598844,852278,0⟩
          (.tip 1 [])
          (.cut 66 ⟨0,0,890915,589687⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(185,66),(10,11)])
            (.cut 37 ⟨708542,0,812379,0⟩
              (.tip 1 [(90,66),(95,39),(10,37)])
              (.tip 1 [])
              (.tip 1 [(10,11)])
              (.tip 1 [])))
          (.tip 1 [(90,65),(95,69),(10,11)])
          (.tip 1 [])))
      (.cut 15 ⟨0,749392,626713,0⟩
        (.tip 1 [])
        (.tip 1 [(110,19),(85,14),(10,50)])
        (.cut 32 ⟨0,827435,539416,0⟩
          (.tip 1 [])
          (.tip 1 [(85,30),(10,50)])
          (.tip 1 [(95,53),(10,29)])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 [])))

private theorem pair6Checked :
    ProductTree.inspect combined ⟨10,95,195,220⟩ 387387811 ⟨999999,999999,999999,999999⟩ pair6Tree = true := by
  decide +kernel

theorem pair6 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩)
    (hl : 258999562 ≤ Quad.dot ⟨90,129,39,99⟩ (levels n)) :
    82510000 ≤ 40*low 9 1000000 n 2 + 50*low 9 1000000 n 3 + 25*low 9 1000000 n 7 := by
  have hmax := levels_max ((show 9 ≤ 14 by decide).trans hn.hn14)
  have hu := ProductTree.sound (combined_valid hn) hmax pair6Checked
  simp only [Quad.dot, levels, Quad.pack] at hu hl
  clear * - hu hl
  omega

private def pair7Tree : ProductTree.Branch :=
  (.cut 34 ⟨0,0,617183,764490⟩
    (.tip 1 [])
    (.tip 1 [])
    (.cut 29 ⟨725720,0,0,702011⟩
      (.cut 3 ⟨490927,391918,0,857519⟩
        (.cut 20 ⟨0,890213,0,835254⟩
          (.tip 1 [])
          (.cut 61 ⟨0,0,462991,890067⟩
            (.tip 1 [])
            (.tip 1 [])
            (.cut 35 ⟨0,0,386295,965619⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(130,35),(40,58),(120,5)])
              (.tip 1 [(130,35),(40,58),(120,5)]))
            (.tip 1 [(90,63),(40,30),(120,47)]))
          (.tip 1 [])
          (.tip 1 [(130,34),(160,53)]))
        (.tip 1 [(130,35),(120,5)])
        (.tip 1 [])
        (.cut 45 ⟨537427,836146,0,754374⟩
          (.cut 55 ⟨0,899802,448681,0⟩
            (.tip 1 [])
            (.tip 1 [(130,30),(30,2)])
            (.tip 1 [(160,53)])
            (.tip 1 []))
          (.cut 46 ⟨590062,469553,0,801385⟩
            (.tip 1 [(90,63),(40,30),(120,76)])
            (.tip 1 [(130,63),(120,41)])
            (.tip 1 [])
            (.tip 1 [(90,34),(40,30),(120,22)]))
          (.tip 1 [])
          (.cut 55 ⟨0,899802,448681,0⟩
            (.tip 1 [])
            (.tip 1 [(40,30),(120,22)])
            (.tip 1 [(40,53),(120,22)])
            (.tip 1 []))))
      (.tip 1 [])
      (.tip 1 [])
      (.cut 22 ⟨670085,747391,0,0⟩
        (.tip 1 [(40,53),(120,21)])
        (.tip 1 [(120,50)])
        (.tip 1 [])
        (.tip 1 [])))
    (.cut 15 ⟨0,748770,627337,0⟩
      (.tip 1 [])
      (.cut 36 ⟨783095,0,725638,0⟩
        (.cut 64 ⟨0,0,794291,680144⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(130,34),(120,22)])
          (.tip 1 [(90,65),(40,39),(120,22)]))
        (.tip 1 [])
        (.cut 29 ⟨750184,0,0,677547⟩
          (.tip 1 [(130,34),(120,22)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(40,14),(120,50)]))
        (.tip 1 []))
      (.cut 22 ⟨670085,747391,0,0⟩
        (.cut 55 ⟨0,899803,448681,0⟩
          (.tip 1 [])
          (.tip 1 [(90,34),(40,30),(120,21)])
          (.tip 1 [(160,53)])
          (.tip 1 []))
        (.tip 1 [(130,34),(120,50)])
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])))

private theorem pair7Checked :
    ProductTree.inspect combined ⟨120,160,130,290⟩ 537428216 ⟨999999,999999,999999,999999⟩ pair7Tree = true := by
  decide +kernel

theorem pair7 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩)
    (hl : 222999643 ≤ Quad.dot ⟨80,102,26,93⟩ (levels n)) :
    82510000 ≤ 40*low 9 1000000 n 2 + 50*low 9 1000000 n 3 + 25*low 9 1000000 n 7 := by
  have hmax := levels_max ((show 9 ≤ 14 by decide).trans hn.hn14)
  have hu := ProductTree.sound (combined_valid hn) hmax pair7Checked
  simp only [Quad.dot, levels, Quad.pack] at hu hl
  clear * - hu hl
  omega

theorem lower_cases {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    (residues n 3 = ⟨2,0,6,1⟩ →
      JointSlots.Input n ⟨2,0,6,1⟩ ∧ 258999562 ≤ Quad.dot ⟨90,129,39,99⟩ (levels n)) ∧
    (residues n 3 = ⟨2,0,7,1⟩ →
      JointSlots.Input n ⟨2,0,7,1⟩ ∧ 222999643 ≤ Quad.dot ⟨80,102,26,93⟩ (levels n)) := by
  choose pos ht hd using fun p => locate (by decide : 1 ≤ 8) n p
  have he (p : ℕ) (hp : p ∈ indices 8) : n % p^3 = pos p :=
    stable_residue hij hj hbad hp (ht p) (hd p)
      (Nat.pow_le_pow_left (Finset.mem_filter.mp hp).2.two_le 3)
      (by
        have hu : p ≤ 2^3 := (Finset.mem_range.mp (Finset.mem_filter.mp hp).1).le
        refine (Nat.pow_le_pow_left hu 3).trans ?_
        rw [← pow_mul]
        rcases four_cases hp with rfl|rfl|rfl|rfl <;>
          exact Nat.pow_le_pow_right (by decide) (by decide))
  have hpos : Quad.pack pos = residues n 3 := by
    unfold Quad.pack residues
    rw [he 2 (by decide),he 3 (by decide),he 5 (by decide),he 7 (by decide)]
  constructor
  · intro hr
    refine ⟨ReverseSeven.of_pack hij hj hbad ht hd (hpos.trans hr), ?_⟩
    obtain ⟨F,hF,hb,hv⟩ := Sides1620.P102.witness hij hj (large hij hj hbad)
    have hl := numerical (M:=627) (E:=259) (C:=8112) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hpos,hr] at hl
    change 259000000 ≤ Quad.dot ⟨90,129,39,99⟩ (levels n) + 357 + 81 at hl
    clear * - hl
    omega
  · intro hr
    exact ⟨ReverseSeven.of_pack hij hj hbad ht hd (hpos.trans hr),
      ReverseSeven.lower hij hj hbad ht hd (hpos.trans hr)⟩

theorem pair_weight {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩ ∨ residues n 3 = ⟨2,0,7,1⟩) :
    82510000 ≤ 40*low 9 1000000 n 2 + 50*low 9 1000000 n 3 + 25*low 9 1000000 n 7 := by
  obtain ⟨h₆,h₇⟩ := lower_cases hij hj hbad
  rcases hr with h|h
  · exact pair6 (h₆ h).1 (h₆ h).2
  · exact pair7 (h₇ h).1 (h₇ h).2

end Erdos699.Peaks.Eight.CommonPeaks
