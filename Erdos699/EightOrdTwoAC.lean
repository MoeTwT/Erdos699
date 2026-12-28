module

public import Erdos699.EightOrdTwoSubsets

/-!
# Shared lower bound for the two unchanged positions in 0612 and 0216

The positions at 2 and 5 agree in both orders. The two trees use the
degree-188 inequalities and the common table extended by rows 8 and 53
from order 6210. Each tree has 24 splits.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Nine Nine.Combine ProductTree

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000

private def acTable : List Row :=
  ⟨⟨0,0,1,1⟩, ⟨0,0,699137,734441⟩, 1432670⟩ ::
  ⟨⟨0,0,1,1⟩, ⟨0,0,722367,724271⟩, 1445846⟩ :: OrdTwo.table

private theorem acTable_valid {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) :
    Valid acTable (levels n) := by
  unfold Valid acTable
  exact List.forall_mem_cons.mpr ⟨valid_fetch (Ord6210.valid hin.large hin.hn14) 8,
    List.forall_mem_cons.mpr ⟨valid_fetch (Ord6210.valid hin.large hin.hn14) 53, OrdTwo.valid hin⟩⟩

private def strict_ac : Row := ⟨⟨1,0,1,0⟩, ⟨999999,0,999999,0⟩, 1475000⟩

private theorem strict_ac_holds {x : Quad} (hx : x.LE ⟨999999,999999,999999,999999⟩) (hs : x.a + x.c < 1475000) :
    strict_ac.holds x := by
  simpa [strict_ac, Row.holds, Row.value, min_eq_left hx.1, min_eq_left hx.2.2.1] using hs

private def acTree0612_ac : Branch :=
  (.cut 91 ⟨735475,0,0,683871⟩
    (.cut 66 ⟨0,0,632300,749366⟩
      (.tip 1 [])
      (.tip 1 [])
      (.cut 103 ⟨0,0,461631,887234⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 104 ⟨630422,0,0,883081⟩
          (.tip 1 [(98,109),(72,112)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(155,64),(57,63),(15,113)]))
        (.cut 152 ⟨659000,774378,0,0⟩
          (.cut 98 ⟨0,823006,558492,0⟩
            (.tip 1 [])
            (.tip 1 [(98,66),(72,61)])
            (.tip 1 [(98,84),(72,112)])
            (.tip 1 []))
          (.cut 95 ⟨0,0,578999,820948⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(15,84),(155,64),(72,63)])
            (.tip 1 [(170,66),(72,63)]))
          (.tip 1 [])
          (.tip 1 [])))
      (.cut 70 ⟨0,748771,627337,0⟩
        (.tip 1 [])
        (.cut 22 ⟨0,0,736338,703497⟩
          (.tip 1 [])
          (.tip 1 [])
          (.cut 1 ⟨0,0,699137,733534⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(15,1),(155,65),(72,63)])
            (.cut 2 ⟨0,0,722367,723480⟩
              (.tip 1 [])
              (.tip 1 [])
              (.cut 63 ⟨707326,710148,0,0⟩
                (.tip 1 [(170,2),(72,63)])
                (.tip 1 [(72,69),(170,65)])
                (.tip 1 [])
                (.tip 1 []))
              (.cut 65 ⟨725720,0,0,702011⟩
                (.cut 69 ⟨0,703212,720307,0⟩
                  (.tip 1 [])
                  (.tip 1 [(130,86),(72,69),(40,65)])
                  (.tip 1 [(155,65),(72,63)])
                  (.tip 1 []))
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(155,65),(72,63)]))))
          (.cut 77 ⟨0,689111,748973,0⟩
            (.tip 1 [])
            (.tip 1 [(25,65),(202,0)])
            (.cut 69 ⟨0,701050,722469,0⟩
              (.tip 1 [])
              (.tip 1 [(72,77),(170,65),(57,0)])
              (.tip 1 [(155,65),(72,63)])
              (.tip 1 []))
            (.tip 1 [])))
        (.cut 152 ⟨659000,774378,0,0⟩
          (.tip 1 [(72,93)])
          (.tip 1 [(155,65),(72,63)])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [])))
    (.tip 1 [])
    (.tip 1 [])
    (.cut 14 ⟨720113,0,794566,0⟩
      (.cut 55 ⟨0,748169,628844,0⟩
        (.tip 1 [])
        (.tip 1 [(202,0),(25,63)])
        (.tip 1 [(72,63)])
        (.tip 1 []))
      (.tip 1 [])
      (.cut 119 ⟨842000,663172,0,0⟩
        (.cut 98 ⟨0,823010,558492,0⟩
          (.tip 1 [])
          (.cut 117 ⟨779000,699974,0,0⟩
            (.cut 82 ⟨674406,710424,0,0⟩
              (.tip 1 [(130,67),(72,19)])
              (.tip 1 [(25,65),(202,0)])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 [(202,0),(25,54)])
            (.tip 1 [])
            (.tip 1 []))
          (.cut 63 ⟨707326,710151,0,0⟩
            (.tip 1 [(72,63)])
            (.tip 1 [(155,65),(72,58)])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 [(25,83),(202,0)])
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])))

private theorem acCheck0612_ac :
    ProductTree.inspect (strict_ac :: acTable) ⟨227,72,202,170⟩ 486999103
      ⟨999999,999999,999999,999999⟩ acTree0612_ac = true := by
  decide +kernel

private theorem sumAC0612 {x : Quad} (hv : Valid acTable x) (hx : x.LE ⟨999999,999999,999999,999999⟩)
    (hl : 486999103 ≤ Quad.dot ⟨227,72,202,170⟩ x) :
    1475000 ≤ x.a + x.c := by
  by_contra! h
  have hv' : Valid (strict_ac :: acTable) x :=
    List.forall_mem_cons.mpr ⟨strict_ac_holds hx h, hv⟩
  exact (not_lt_of_ge hl) (ProductTree.sound hv' hx acCheck0612_ac)

theorem Ord0612.levels_ac {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, Slots.top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨0,6,1,2⟩) (hin : JointSlots.Input n ⟨0,6,1,2⟩) :
    1475000 ≤ (levels n).a + (levels n).c :=
  sumAC0612 (acTable_valid hin) (levels_max (le_trans (by decide) hin.hn14))
    (Ord0612.main_bound hij hj hbad ht hd hw)

private def acTree0216_ac : Branch :=
  (.cut 105 ⟨673417,710847,0,0⟩
    (.cut 70 ⟨0,748771,627337,0⟩
      (.tip 1 [])
      (.cut 1 ⟨0,0,699137,733539⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 66 ⟨0,0,617176,764490⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(72,109),(155,63)])
          (.tip 1 [(72,66),(130,8),(40,63)]))
        (.cut 106 ⟨0,673997,757182,0⟩
          (.tip 1 [])
          (.tip 1 [(202,0)])
          (.tip 1 [(32,86),(170,77)])
          (.tip 1 [])))
      (.cut 101 ⟨0,844294,523159,0⟩
        (.tip 1 [])
        (.cut 62 ⟨0,0,569543,840007⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(98,10),(72,112)])
          (.tip 1 [(72,108),(130,102),(40,10)]))
        (.cut 116 ⟨0,903387,436494,0⟩
          (.tip 1 [])
          (.tip 1 [(98,107),(72,112)])
          (.tip 1 [(98,93),(72,112)])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 []))
    (.cut 14 ⟨720113,0,794566,0⟩
      (.cut 66 ⟨0,0,632300,749373⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(72,109),(155,63)])
        (.cut 110 ⟨0,674808,755300,0⟩
          (.tip 1 [])
          (.tip 1 [(202,0)])
          (.cut 86 ⟨0,0,736679,703360⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(72,86),(130,69),(40,63)])
            (.tip 1 [(170,77),(32,0)]))
          (.tip 1 [])))
      (.tip 1 [])
      (.cut 91 ⟨735475,0,0,683870⟩
        (.cut 66 ⟨0,0,632300,749367⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(72,109),(155,63)])
          (.cut 2 ⟨0,0,722367,723481⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(170,69),(72,65)])
            (.cut 69 ⟨0,701050,722469,0⟩
              (.tip 1 [])
              (.cut 77 ⟨0,689110,748973,0⟩
                (.tip 1 [])
                (.tip 1 [(25,65),(202,0)])
                (.tip 1 [(170,77),(72,65),(32,0)])
                (.tip 1 []))
              (.tip 1 [(170,69),(72,65)])
              (.tip 1 []))))
        (.tip 1 [])
        (.tip 1 [])
        (.cut 51 ⟨886858,592088,0,0⟩
          (.cut 146 ⟨764000,0,732646,0⟩
            (.tip 1 [(25,65),(202,0)])
            (.tip 1 [])
            (.cut 181 ⟨839000,665456,0,0⟩
              (.cut 153 ⟨809000,685935,0,0⟩
                (.cut 117 ⟨779000,699974,0,0⟩
                  (.cut 65 ⟨750184,0,0,677547⟩
                    (.tip 1 [(47,69),(72,65),(155,0)])
                    (.tip 1 [])
                    (.tip 1 [])
                    (.cut 63 ⟨707326,710148,0,0⟩
                      (.tip 1 [(170,69)])
                      (.tip 1 [(202,0),(25,63)])
                      (.tip 1 [])
                      (.tip 1 [])))
                  (.tip 1 [(25,65),(202,0)])
                  (.tip 1 [])
                  (.tip 1 []))
                (.tip 1 [(25,65),(202,0)])
                (.tip 1 [])
                (.tip 1 []))
              (.tip 1 [(25,50),(202,0)])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 []))
          (.tip 1 [(25,83),(202,0)])
          (.tip 1 [])
          (.tip 1 [])))
      (.tip 1 []))
    (.tip 1 [])
    (.tip 1 []))

private theorem acCheck0216_ac :
    ProductTree.inspect (strict_ac :: acTable) ⟨227,170,202,72⟩ 486999103
      ⟨999999,999999,999999,999999⟩ acTree0216_ac = true := by
  decide +kernel

private theorem sumAC0216 {x : Quad} (hv : Valid acTable x) (hx : x.LE ⟨999999,999999,999999,999999⟩)
    (hl : 486999103 ≤ Quad.dot ⟨227,170,202,72⟩ x) :
    1475000 ≤ x.a + x.c := by
  by_contra! h
  have hv' : Valid (strict_ac :: acTable) x :=
    List.forall_mem_cons.mpr ⟨strict_ac_holds hx h, hv⟩
  exact (not_lt_of_ge hl) (ProductTree.sound hv' hx acCheck0216_ac)

theorem Ord0216.levels_ac {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, Slots.top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨0,2,1,6⟩) (hin : JointSlots.Input n ⟨0,2,1,6⟩) :
    1475000 ≤ (levels n).a + (levels n).c :=
  sumAC0216 (acTable_valid hin) (levels_max (le_trans (by decide) hin.hn14))
    (Ord0216.main_bound hij hj hbad ht hd hw)

end Erdos699.Peaks.Eight
