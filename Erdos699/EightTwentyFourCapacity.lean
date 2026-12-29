module

public import Erdos699.EightTwentyFourRows
public import Erdos699.EightPeakRange5102

/-! # Seven weighted estimates for the occupied row exponents -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFour
open Finset Slots Nine Nine.Combine Solo ShortSpan Residual ProductTree PeakBoundary

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 10000000
set_option maxRecDepth 60000

def capacityRows : List Nine.Combine.Row :=
  ⟨⟨1,1,1,1⟩,⟨999999,999999,999999,999999⟩,2885150⟩ :: fullTable

structure Capacity (x : Quad) : Prop where
  table : Valid capacityRows x
  bound : x.LE ⟨800899,820199,833899,844599⟩

theorem capacity {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) : Capacity (levels n) := by
  have ht := slot_lt n
  have hd := slot_dvd n
  have hw := slot_pack hij hj hbad
  have hs : (Quad.pack (slot n)).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad hs (hd 2) (hd 3) (hd 5) (hd 7)
  have hn := PeakBoundary.triple_large hij hj hbad (Or.inr (Or.inl hr))
  have hy : (levels n).LE (levels n) := ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  have hv := vector_le n j (slot n)
  have h87 := (lower87 hij hj hbad ht hd hw (by
    rw [hr]; decide +kernel)).trans (Quad.dot_mono _ hv)
  have h118 := (lower118 hij hj hbad ht hd hw (by
    rw [hr]; decide +kernel)).trans (Quad.dot_mono _ hv)
  rw [hr] at h87 h118
  have hb := PeakBoundary.range5102 hin hn hy h87 h118
  have hx := PeakBoundary.below_max hin hy
  refine ⟨List.forall_mem_cons.mpr ⟨?_,full_valid hin hn⟩,hb.2.1⟩
  simpa [Nine.Combine.Row.holds,Nine.Combine.Row.value,Quad.sum,min_eq_left hx.1,min_eq_left hx.2.1,
    min_eq_left hx.2.2.1,min_eq_left hx.2.2.2] using Nat.lt_succ_of_le hb.2.2.2

namespace Capacity
variable {x : Quad}

private def tree_twins : Branch :=
  (.cut 131 ⟨0,0,722367,723480⟩
    (.tip 1 [])
    (.tip 1 [])
    (.tip 1 [(1,642),(3,0)])
    (.cut 12 ⟨729987,0,756036,0⟩
      (.cut 692 ⟨0,696763,741322,0⟩
        (.tip 1 [])
        (.cut 38 ⟨704298,0,809368,0⟩
          (.cut 626 ⟨0,0,813455,648069⟩
            (.tip 1 [])
            (.tip 1 [])
            (.cut 635 ⟨0,647666,778285,0⟩
              (.tip 1 [])
              (.tip 1 [(3,691),(1,44)])
              (.tip 1 [(1,695),(1,692),(2,0)])
              (.tip 1 []))
            (.tip 1 [(1,54),(3,696)]))
          (.tip 1 [])
          (.cut 26 ⟨720274,0,782027,0⟩
            (.cut 44 ⟨0,641483,794656,0⟩
              (.tip 1 [])
              (.cut 28 ⟨0,0,771529,685762⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(3,695)])
                (.tip 1 [(3,682),(1,40)]))
              (.cut 48 ⟨0,651839,776470,0⟩
                (.tip 1 [])
                (.tip 1 [(3,691),(1,48)])
                (.tip 1 [(3,0)])
                (.tip 1 []))
              (.tip 1 []))
            (.tip 1 [])
            (.cut 128 ⟨0,657769,773617,0⟩
              (.tip 1 [])
              (.cut 695 ⟨0,0,761674,696342⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(3,59),(1,27)])
                (.tip 1 [(3,695),(1,696)]))
              (.cut 695 ⟨0,0,759722,698293⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(1,27),(3,0)])
                (.tip 1 [(1,695),(1,692),(2,0)]))
              (.tip 1 []))
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 [(3,0)])
        (.tip 1 []))
      (.tip 1 [])
      (.cut 58 ⟨707326,709375,0,0⟩
        (.tip 1 [(3,0)])
        (.cut 3 ⟨753928,0,730859,0⟩
          (.cut 714 ⟨747613,0,743222,0⟩
            (.cut 59 ⟨728679,0,0,698234⟩
              (.tip 1 [(3,0)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(3,692),(3,59),(1,759)]))
            (.tip 1 [])
            (.tip 1 [(1,760),(3,0)])
            (.tip 1 []))
          (.tip 1 [])
          (.cut 14 ⟨786100,0,717125,0⟩
            (.tip 1 [(1,37),(3,0)])
            (.tip 1 [])
            (.tip 1 [(1,642),(3,0)])
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])))

private theorem checked_twins :
    inspectAny capacityRows [(⟨4,3,4,3⟩, 10155600), (⟨4,3,5,3⟩, 10907600)]
      ⟨800899,820199,833899,844599⟩ tree_twins = true := by decide +kernel

theorem twins (h : Capacity x) (h0 : 10155600 ≤ Quad.dot ⟨4,3,4,3⟩ x) (h1 : 10907600 ≤ Quad.dot ⟨4,3,5,3⟩ x) : False := by
  apply soundAny h.table h.bound checked_twins
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨h0, h1, fun _ => trivial⟩

private def tree_early : Branch :=
  (.cut 57 ⟨0,706556,713853,0⟩
    (.tip 1 [])
    (.cut 48 ⟨0,650483,777827,0⟩
      (.tip 1 [])
      (.tip 1 [(3,618),(2,0)])
      (.tip 1 [(3,692),(2,0)])
      (.tip 1 []))
    (.cut 670 ⟨0,748165,628844,0⟩
      (.tip 1 [])
      (.tip 1 [(3,115),(2,0)])
      (.tip 1 [(3,717),(2,0)])
      (.tip 1 []))
    (.tip 1 []))

private theorem checked_early :
    inspectAny capacityRows [(⟨2,5,5,2⟩, 10272300)]
      ⟨800899,820199,833899,844599⟩ tree_early = true := by decide +kernel

theorem early (h : Capacity x) (h0 : 10272300 ≤ Quad.dot ⟨2,5,5,2⟩ x) : False := by
  apply soundAny h.table h.bound checked_early
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨h0, fun _ => trivial⟩

private def tree_later : Branch :=
  (.cut 49 ⟨0,0,608171,734653⟩
    (.tip 1 [])
    (.tip 1 [])
    (.tip 1 [(3,723),(2,0)])
    (.cut 28 ⟨0,0,771529,685762⟩
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(3,695),(2,0)])
      (.cut 696 ⟨0,662514,771257,0⟩
        (.tip 1 [])
        (.cut 53 ⟨0,0,811011,658763⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(3,682),(2,0)])
          (.tip 1 [(3,54),(2,0)]))
        (.tip 1 [(2,0)])
        (.tip 1 []))))

private theorem checked_later :
    inspectAny capacityRows [(⟨2,2,5,5⟩, 10266300)]
      ⟨800899,820199,833899,844599⟩ tree_later = true := by decide +kernel

theorem later (h : Capacity x) (h0 : 10266300 ≤ Quad.dot ⟨2,2,5,5⟩ x) : False := by
  apply soundAny h.table h.bound checked_later
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨h0, fun _ => trivial⟩

private def tree_triple : Branch :=
  (.cut 49 ⟨0,0,608171,734653⟩
    (.tip 1 [])
    (.tip 1 [])
    (.cut 712 ⟨0,0,582699,812647⟩
      (.tip 1 [])
      (.tip 1 [])
      (.cut 457 ⟨662000,759645,0,0⟩
        (.cut 176 ⟨621277,787921,0,827022⟩
          (.tip 1 [(3,83),(3,148),(2,238)])
          (.tip 1 [(5,83),(2,458)])
          (.tip 1 [])
          (.tip 1 [(3,711),(3,148),(2,172)]))
        (.tip 1 [(3,83),(2,0)])
        (.tip 1 [])
        (.tip 1 []))
      (.cut 451 ⟨655999,796410,0,0⟩
        (.cut 135 ⟨0,798814,588666,0⟩
          (.tip 1 [])
          (.tip 1 [(5,201),(1,135),(2,452)])
          (.tip 1 [(3,712),(3,148),(2,172)])
          (.tip 1 []))
        (.tip 1 [(3,201),(2,0)])
        (.tip 1 [])
        (.tip 1 [])))
    (.cut 57 ⟨0,706557,713853,0⟩
      (.tip 1 [])
      (.cut 635 ⟨0,646568,779383,0⟩
        (.tip 1 [])
        (.cut 29 ⟨0,0,792455,674001⟩
          (.tip 1 [])
          (.tip 1 [])
          (.cut 695 ⟨0,0,761049,696966⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(3,701),(2,0)])
            (.tip 1 [(3,691),(1,635),(2,0)]))
          (.cut 41 ⟨709811,0,803767,0⟩
            (.tip 1 [(5,54),(1,618)])
            (.tip 1 [])
            (.tip 1 [(1,51),(3,44),(2,0)])
            (.tip 1 [])))
        (.cut 701 ⟨0,0,736679,703360⟩
          (.tip 1 [])
          (.tip 1 [])
          (.cut 131 ⟨0,0,722367,723480⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(1,110),(3,684),(2,0)])
            (.tip 1 [(1,701),(3,127),(2,0)]))
          (.cut 725 ⟨0,676102,754004,0⟩
            (.tip 1 [])
            (.tip 1 [(3,695),(1,696),(2,0)])
            (.tip 1 [(1,701),(3,692),(2,0)])
            (.tip 1 [])))
        (.tip 1 []))
      (.cut 670 ⟨0,748165,628844,0⟩
        (.tip 1 [])
        (.cut 58 ⟨706355,710347,0,0⟩
          (.tip 1 [(3,110),(3,115),(2,58)])
          (.tip 1 [(3,110),(1,56),(2,0)])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [(1,49),(3,717),(2,0)])
        (.tip 1 []))
      (.tip 1 [])))

private theorem checked_triple :
    inspectAny capacityRows [(⟨2,5,6,5⟩, 13020500)]
      ⟨800899,820199,833899,844599⟩ tree_triple = true := by decide +kernel

theorem triple (h : Capacity x) (h0 : 13020500 ≤ Quad.dot ⟨2,5,6,5⟩ x) : False := by
  apply soundAny h.table h.bound checked_triple
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨h0, fun _ => trivial⟩

private def tree_second : Branch :=
  (.cut 57 ⟨0,706556,713853,0⟩
    (.tip 1 [])
    (.cut 635 ⟨0,647666,778285,0⟩
      (.tip 1 [])
      (.cut 26 ⟨720274,0,782027,0⟩
        (.cut 52 ⟨0,0,808744,664414⟩
          (.tip 1 [])
          (.tip 1 [])
          (.cut 701 ⟨0,0,736679,703361⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(3,0)])
            (.tip 1 [(3,691),(3,40)]))
          (.cut 35 ⟨699797,0,820249,0⟩
            (.tip 1 [(3,54),(3,618)])
            (.tip 1 [])
            (.tip 1 [(3,671),(3,40)])
            (.tip 1 [])))
        (.tip 1 [])
        (.cut 714 ⟨747613,0,743222,0⟩
          (.tip 1 [(2,635),(1,39),(3,0)])
          (.tip 1 [])
          (.tip 1 [(1,37),(3,0)])
          (.tip 1 []))
        (.tip 1 []))
      (.cut 61 ⟨0,677454,753139,0⟩
        (.tip 1 [])
        (.cut 714 ⟨747613,0,743222,0⟩
          (.cut 695 ⟨0,0,759722,698293⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(3,721),(3,0)])
            (.cut 27 ⟨729884,0,756326,0⟩
              (.tip 1 [(3,695),(3,696)])
              (.tip 1 [])
              (.tip 1 [(6,61),(3,59)])
              (.tip 1 [])))
          (.tip 1 [])
          (.cut 651 ⟨773745,0,721698,0⟩
            (.tip 1 [(1,37),(3,0)])
            (.tip 1 [])
            (.tip 1 [(1,642),(3,0)])
            (.tip 1 []))
          (.tip 1 []))
        (.cut 3 ⟨753928,0,730859,0⟩
          (.cut 59 ⟨724901,0,0,702011⟩
            (.cut 701 ⟨0,0,734909,705130⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(3,127),(3,0)])
              (.tip 1 [(6,692),(3,59)]))
            (.tip 1 [])
            (.tip 1 [])
            (.cut 692 ⟨0,695750,742333,0⟩
              (.tip 1 [])
              (.tip 1 [(6,692),(3,59)])
              (.tip 1 [(6,692),(3,59)])
              (.tip 1 [])))
          (.tip 1 [])
          (.cut 49 ⟨0,0,608171,734654⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(1,269),(3,0)])
            (.cut 651 ⟨775260,0,720183,0⟩
              (.cut 684 ⟨0,701050,722469,0⟩
                (.tip 1 [])
                (.cut 706 ⟨735475,0,0,683869⟩
                  (.tip 1 [(3,684),(3,0)])
                  (.tip 1 [])
                  (.tip 1 [])
                  (.cut 37 ⟨769691,0,727146,0⟩
                    (.tip 1 [(5,684),(3,59),(1,37)])
                    (.tip 1 [])
                    (.tip 1 [(5,684),(3,59),(1,651)])
                    (.tip 1 [])))
                (.cut 706 ⟨735475,0,0,683869⟩
                  (.tip 1 [(3,684),(3,0)])
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [(6,684),(3,59)]))
                (.tip 1 []))
              (.tip 1 [])
              (.cut 273 ⟨782000,698176,0,0⟩
                (.cut 271 ⟨774000,703282,0,0⟩
                  (.cut 706 ⟨735475,0,0,683869⟩
                    (.tip 1 [(3,56),(3,0)])
                    (.tip 1 [])
                    (.tip 1 [])
                    (.tip 1 [(6,56),(3,59)]))
                  (.cut 59 ⟨743539,0,0,683373⟩
                    (.tip 1 [(3,59)])
                    (.tip 1 [])
                    (.tip 1 [])
                    (.tip 1 [(3,59),(1,272)]))
                  (.tip 1 [])
                  (.tip 1 []))
                (.cut 642 ⟨791477,0,712812,0⟩
                  (.tip 1 [(1,276),(3,0)])
                  (.tip 1 [])
                  (.tip 1 [(1,642),(3,0)])
                  (.tip 1 []))
                (.tip 1 [])
                (.tip 1 []))
              (.tip 1 [])))
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 []))
    (.cut 670 ⟨0,748165,628844,0⟩
      (.tip 1 [])
      (.cut 58 ⟨707326,709374,0,0⟩
        (.tip 1 [(2,115),(1,58),(3,0)])
        (.cut 621 ⟨782833,697700,0,0⟩
          (.cut 59 ⟨724901,0,0,702011⟩
            (.tip 1 [(3,56),(3,0)])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(6,56),(3,59)]))
          (.tip 1 [(1,642),(3,0)])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))
      (.cut 101 ⟨670155,734250,0,0⟩
        (.tip 1 [(3,717),(3,0)])
        (.tip 1 [(1,58),(3,0)])
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 []))
    (.tip 1 []))

private theorem checked_second :
    inspectAny capacityRows [(⟨4,6,6,3⟩, 13707500)]
      ⟨800899,820199,833899,844599⟩ tree_second = true := by decide +kernel

theorem second (h : Capacity x) (h0 : 13707500 ≤ Quad.dot ⟨4,6,6,3⟩ x) : False := by
  apply soundAny h.table h.bound checked_second
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨h0, fun _ => trivial⟩

private def tree_endpt : Branch :=
  (.cut 49 ⟨0,0,608171,734653⟩
    (.tip 1 [])
    (.tip 1 [])
    (.cut 288 ⟨720000,0,0,789426⟩
      (.tip 1 [(3,723),(1,121),(3,0)])
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(2,129),(2,59),(3,0)]))
    (.cut 28 ⟨0,0,771529,685762⟩
      (.tip 1 [])
      (.tip 1 [])
      (.cut 17 ⟨732125,0,0,686036⟩
        (.cut 637 ⟨0,0,735804,704032⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(2,110),(2,59),(3,0)])
          (.tip 1 [(3,695),(1,59),(3,0)]))
        (.tip 1 [])
        (.tip 1 [])
        (.cut 3 ⟨753928,0,730859,0⟩
          (.tip 1 [(2,59),(3,0)])
          (.tip 1 [])
          (.tip 1 [(2,59),(3,0)])
          (.tip 1 [])))
      (.cut 39 ⟨727252,0,772527,0⟩
        (.cut 721 ⟨0,673996,757182,0⟩
          (.tip 1 [])
          (.cut 52 ⟨0,0,808859,664299⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(3,682),(3,0)])
            (.tip 1 [(3,54),(3,0)]))
          (.tip 1 [(3,0)])
          (.tip 1 []))
        (.tip 1 [])
        (.cut 3 ⟨753928,0,730859,0⟩
          (.tip 1 [(2,59),(3,0)])
          (.tip 1 [])
          (.tip 1 [(2,59),(3,0)])
          (.tip 1 []))
        (.tip 1 []))))

private theorem checked_endpt :
    inspectAny capacityRows [(⟨5,3,6,7⟩, 15289500)]
      ⟨800899,820199,833899,844599⟩ tree_endpt = true := by decide +kernel

theorem endpt (h : Capacity x) (h0 : 15289500 ≤ Quad.dot ⟨5,3,6,7⟩ x) : False := by
  apply soundAny h.table h.bound checked_endpt
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨h0, fun _ => trivial⟩

private def tree_middle : Branch :=
  (.cut 49 ⟨0,0,608171,734653⟩
    (.tip 1 [])
    (.tip 1 [])
    (.tip 1 [(14,723),(10,59),(30,0)])
    (.cut 12 ⟨729987,0,756036,0⟩
      (.cut 28 ⟨0,0,771529,685762⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 709 ⟨0,714346,704511,0⟩
          (.tip 1 [])
          (.cut 637 ⟨0,0,736338,703497⟩
            (.tip 1 [])
            (.tip 1 [])
            (.cut 131 ⟨0,0,722367,723480⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(14,110),(10,59),(30,0)])
              (.tip 1 [(14,701),(10,59),(30,0)]))
            (.tip 1 [(24,695),(30,0)]))
          (.tip 1 [(14,110),(10,59),(30,0)])
          (.tip 1 []))
        (.cut 725 ⟨0,676204,753903,0⟩
          (.tip 1 [])
          (.cut 626 ⟨0,0,813455,648069⟩
            (.tip 1 [])
            (.tip 1 [])
            (.cut 44 ⟨0,641483,794656,0⟩
              (.tip 1 [])
              (.tip 1 [(54,682)])
              (.tip 1 [(24,682),(30,696)])
              (.tip 1 []))
            (.tip 1 [(24,54),(30,696)]))
          (.tip 1 [(30,0)])
          (.tip 1 [])))
      (.tip 1 [])
      (.cut 706 ⟨734142,0,0,685203⟩
        (.cut 709 ⟨0,715344,703513,0⟩
          (.tip 1 [])
          (.cut 701 ⟨0,0,734909,705130⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(14,110),(10,59),(30,0)])
            (.tip 1 [(14,701),(10,59),(30,0)]))
          (.tip 1 [(14,110),(10,59),(30,0)])
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(10,37),(30,0)]))
      (.tip 1 [])))

private theorem checked_middle :
    inspectAny capacityRows [(⟨40,30,54,54⟩, 129070568)]
      ⟨800899,820199,833899,844599⟩ tree_middle = true := by decide +kernel

theorem middle (h : Capacity x) (h0 : 129070568 ≤ Quad.dot ⟨40,30,54,54⟩ x) : False := by
  apply soundAny h.table h.bound checked_middle
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨h0, fun _ => trivial⟩

end Capacity
end Erdos699.Peaks.Eight.Quint.TwentyFour
