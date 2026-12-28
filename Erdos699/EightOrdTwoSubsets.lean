module

public import Erdos699.EightOrdTwoBounds

/-!
# Six lower bounds for sums of levels in the orders 0612 and 0216

For each sum, its strict upper bound gives one additional row.
The twelve trees use the degree-188 interpolation inequalities and
the common table extended by the eighth indexed row from order 6210.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Nine Nine.Combine ProductTree

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000

private def subsetTable : List Row :=
  ⟨⟨0,0,1,1⟩, ⟨0,0,699137,734441⟩, 1432670⟩ :: OrdTwo.table

private theorem subsetTable_valid {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) :
    Valid subsetTable (levels n) := by
  unfold Valid subsetTable
  exact List.forall_mem_cons.mpr ⟨valid_fetch (Ord6210.valid hin.large hin.hn14) 8, OrdTwo.valid hin⟩

private def row_ab : Row := ⟨⟨1,1,0,0⟩, ⟨999999,999999,0,0⟩, 1330000⟩

private theorem row_ab_holds {x : Quad} (hx : x.LE ⟨999999,999999,999999,999999⟩) (hs : x.a + x.b < 1330000) :
    row_ab.holds x := by
  simpa [row_ab, Row.holds, Row.value, min_eq_left hx.1, min_eq_left hx.2.1] using hs

private def row_ac : Row := ⟨⟨1,0,1,0⟩, ⟨999999,0,999999,0⟩, 1450000⟩

private theorem row_ac_holds {x : Quad} (hx : x.LE ⟨999999,999999,999999,999999⟩) (hs : x.a + x.c < 1450000) :
    row_ac.holds x := by
  simpa [row_ac, Row.holds, Row.value, min_eq_left hx.1, min_eq_left hx.2.2.1] using hs

private def row_bc : Row := ⟨⟨0,1,1,0⟩, ⟨0,999999,999999,0⟩, 1180000⟩

private theorem row_bc_holds {x : Quad} (hx : x.LE ⟨999999,999999,999999,999999⟩) (hs : x.b + x.c < 1180000) :
    row_bc.holds x := by
  simpa [row_bc, Row.holds, Row.value, min_eq_left hx.2.1, min_eq_left hx.2.2.1] using hs

private def row_ad : Row := ⟨⟨1,0,0,1⟩, ⟨999999,0,0,999999⟩, 1350000⟩

private theorem row_ad_holds {x : Quad} (hx : x.LE ⟨999999,999999,999999,999999⟩) (hs : x.a + x.d < 1350000) :
    row_ad.holds x := by
  simpa [row_ad, Row.holds, Row.value, min_eq_left hx.1, min_eq_left hx.2.2.2] using hs

private def row_cd : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,999999,999999⟩, 1265000⟩

private theorem row_cd_holds {x : Quad} (hx : x.LE ⟨999999,999999,999999,999999⟩) (hs : x.c + x.d < 1265000) :
    row_cd.holds x := by
  simpa [row_cd, Row.holds, Row.value, min_eq_left hx.2.2.1, min_eq_left hx.2.2.2] using hs

private def row_acd : Row := ⟨⟨1,0,1,1⟩, ⟨999999,0,999999,999999⟩, 2100000⟩

private theorem row_acd_holds {x : Quad} (hx : x.LE ⟨999999,999999,999999,999999⟩) (hs : x.a + x.c + x.d < 2100000) :
    row_acd.holds x := by
  simpa [row_acd, Row.holds, Row.value, min_eq_left hx.1, min_eq_left hx.2.2.1, min_eq_left hx.2.2.2] using hs

private def tree0612_ab : Branch :=
  (.cut 65 ⟨0,0,632300,749366⟩
    (.tip 1 [])
    (.tip 1 [])
    (.cut 90 ⟨735475,0,0,683871⟩
      (.cut 87 ⟨0,0,530751,877212⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(15,71),(155,108),(72,0)])
        (.tip 1 [(15,65),(155,63),(72,0)]))
      (.tip 1 [])
      (.tip 1 [])
      (.cut 176 ⟨878000,617615,0,0⟩
        (.tip 1 [(155,49),(72,0)])
        (.cut 82 ⟨961831,0,0,632904⟩
          (.tip 1 [(155,82),(72,0)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(155,59),(72,0)]))
        (.tip 1 [])
        (.tip 1 [])))
    (.cut 98 ⟨747613,0,743222,0⟩
      (.cut 78 ⟨0,0,842787,603479⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 68 ⟨0,701050,722469,0⟩
          (.tip 1 [])
          (.cut 79 ⟨0,0,770066,687949⟩
            (.tip 1 [])
            (.tip 1 [])
            (.cut 85 ⟨0,0,734909,705130⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(15,65),(155,64),(72,0)])
              (.tip 1 [(15,79),(155,64),(72,0)]))
            (.cut 13 ⟨720113,0,794566,0⟩
              (.cut 55 ⟨0,0,812523,651309⟩
                (.tip 1 [])
                (.tip 1 [])
                (.cut 66 ⟨0,0,794126,674113⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [(170,75),(72,0)])
                  (.tip 1 [(170,55),(72,0)]))
                (.tip 1 [(170,67),(72,0)]))
              (.tip 1 [])
              (.cut 66 ⟨0,0,788042,680197⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(15,75),(155,64),(72,0)])
                (.tip 1 [(170,66),(32,143),(72,0)]))
              (.tip 1 [])))
          (.tip 1 [(15,65),(155,64),(72,0)])
          (.tip 1 []))
        (.cut 99 ⟨647613,0,880895,0⟩
          (.cut 113 ⟨0,525425,943426,0⟩
            (.tip 1 [])
            (.cut 91 ⟨0,0,944369,564122⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(170,91),(32,113)])
              (.tip 1 [(130,91),(72,114)]))
            (.cut 19 ⟨0,646568,779383,0⟩
              (.tip 1 [])
              (.tip 1 [(130,91),(72,72)])
              (.tip 1 [(72,0)])
              (.tip 1 []))
            (.tip 1 []))
          (.tip 1 [])
          (.cut 105 ⟨0,673996,757182,0⟩
            (.tip 1 [])
            (.cut 14 ⟨699111,0,848900,0⟩
              (.tip 1 [(170,88),(72,0)])
              (.tip 1 [])
              (.tip 1 [(47,78),(155,13),(72,0)])
              (.tip 1 []))
            (.tip 1 [(155,143),(72,0)])
            (.tip 1 []))
          (.tip 1 [])))
      (.tip 1 [])
      (.cut 181 ⟨827085,674198,0,0⟩
        (.cut 64 ⟨750184,0,0,677547⟩
          (.tip 1 [(15,85),(155,64),(72,0)])
          (.tip 1 [])
          (.tip 1 [])
          (.cut 62 ⟨707326,710149,0,0⟩
            (.tip 1 [(72,0)])
            (.cut 26 ⟨793061,0,711228,0⟩
              (.tip 1 [(155,26),(72,0)])
              (.tip 1 [])
              (.tip 1 [(155,32),(72,0)])
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 [])))
        (.cut 28 ⟨879957,0,634126,0⟩
          (.cut 64 ⟨750184,0,0,677547⟩
            (.tip 1 [(15,85),(155,64),(72,0)])
            (.tip 1 [])
            (.tip 1 [])
            (.cut 171 ⟨815001,0,698585,0⟩
              (.cut 26 ⟨791477,0,712812,0⟩
                (.tip 1 [(155,35),(72,0)])
                (.tip 1 [])
                (.tip 1 [(155,32),(72,0)])
                (.tip 1 []))
              (.tip 1 [])
              (.cut 29 ⟨853864,0,672682,0⟩
                (.tip 1 [(155,49),(72,0)])
                (.tip 1 [])
                (.tip 1 [(155,49),(72,0)])
                (.tip 1 []))
              (.tip 1 [])))
          (.tip 1 [])
          (.cut 135 ⟨869000,0,0,659118⟩
            (.tip 1 [(15,65),(155,64),(72,0)])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(155,82),(72,0)]))
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])))

private theorem check0612_ab :
    ProductTree.inspect (row_ab :: subsetTable) ⟨227,72,202,170⟩ 486999103
      ⟨999999,999999,999999,999999⟩ tree0612_ab = true := by
  decide +kernel

private def tree0612_ac : Branch :=
  (.cut 90 ⟨735475,0,0,683871⟩
    (.cut 65 ⟨0,0,632300,749366⟩
      (.tip 1 [])
      (.tip 1 [])
      (.cut 102 ⟨0,0,461631,887234⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 103 ⟨630422,0,0,883081⟩
          (.tip 1 [(98,108),(72,111)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(155,63),(57,62),(15,112)]))
        (.cut 151 ⟨659000,774378,0,0⟩
          (.cut 97 ⟨0,823006,558492,0⟩
            (.tip 1 [])
            (.tip 1 [(98,65),(72,60)])
            (.tip 1 [(98,83),(72,111)])
            (.tip 1 []))
          (.cut 94 ⟨0,0,578999,820948⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(15,83),(155,63),(72,62)])
            (.tip 1 [(170,65),(72,62)]))
          (.tip 1 [])
          (.tip 1 [])))
      (.cut 69 ⟨0,748771,627337,0⟩
        (.tip 1 [])
        (.cut 85 ⟨0,0,736679,703360⟩
          (.tip 1 [])
          (.tip 1 [])
          (.cut 1 ⟨0,0,699137,733534⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(15,1),(155,64),(72,62)])
            (.cut 68 ⟨0,703114,720405,0⟩
              (.tip 1 [])
              (.tip 1 [(25,64),(202,0)])
              (.tip 1 [(15,1),(155,64),(72,62)])
              (.tip 1 [])))
          (.tip 1 [(202,0),(25,62)]))
        (.cut 151 ⟨659000,774378,0,0⟩
          (.tip 1 [(72,92)])
          (.tip 1 [(155,64),(72,62)])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [])))
    (.tip 1 [])
    (.tip 1 [])
    (.cut 13 ⟨720113,0,794566,0⟩
      (.cut 54 ⟨0,748169,628844,0⟩
        (.tip 1 [])
        (.tip 1 [(202,0),(25,62)])
        (.tip 1 [(72,62)])
        (.tip 1 []))
      (.tip 1 [])
      (.cut 118 ⟨842000,663172,0,0⟩
        (.cut 70 ⟨0,827439,539416,0⟩
          (.tip 1 [])
          (.cut 62 ⟨707326,710151,0,0⟩
            (.tip 2 [(47,18),(357,0),(97,62)])
            (.tip 1 [(202,0),(25,57)])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [(155,64),(72,62)])
          (.tip 1 []))
        (.tip 1 [(25,82),(202,0)])
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])))

private theorem check0612_ac :
    ProductTree.inspect (row_ac :: subsetTable) ⟨227,72,202,170⟩ 486999103
      ⟨999999,999999,999999,999999⟩ tree0612_ac = true := by
  decide +kernel

private def tree0612_bc : Branch :=
  (.cut 90 ⟨735475,0,0,683871⟩
    (.cut 65 ⟨0,0,632300,749366⟩
      (.tip 1 [])
      (.tip 1 [])
      (.cut 87 ⟨0,0,530751,877212⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(72,0),(170,108)])
        (.tip 1 [(72,0),(170,63)]))
      (.cut 78 ⟨0,0,842787,603479⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(130,67),(72,0),(40,64)])
        (.tip 1 [(130,91),(72,0)])))
    (.tip 1 [])
    (.tip 1 [])
    (.cut 35 ⟨773745,0,721698,0⟩
      (.cut 14 ⟨699111,0,848900,0⟩
        (.cut 88 ⟨0,0,872993,598451⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(130,67),(72,0)])
          (.tip 1 [(130,91),(72,0)]))
        (.tip 1 [])
        (.tip 1 [(130,67),(72,0),(40,64)])
        (.tip 1 []))
      (.tip 1 [])
      (.cut 120 ⟨851000,657464,0,0⟩
        (.cut 62 ⟨707326,710151,0,0⟩
          (.tip 1 [(72,0)])
          (.cut 39 ⟨825008,0,693885,0⟩
            (.tip 1 [(72,0),(170,64),(57,32)])
            (.tip 1 [])
            (.tip 1 [(72,0),(170,64),(57,27)])
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 []))
        (.cut 24 ⟨913140,0,602359,0⟩
          (.cut 30 ⟨861955,0,660563,0⟩
            (.cut 146 ⟨833000,0,689801,0⟩
              (.tip 1 [(72,0),(170,64),(57,32)])
              (.tip 1 [])
              (.tip 1 [(72,0),(170,49),(57,36)])
              (.tip 1 []))
            (.tip 1 [])
            (.cut 37 ⟨885314,0,629943,0⟩
              (.tip 1 [(72,0),(170,49),(57,31)])
              (.tip 1 [])
              (.tip 1 [(72,0),(170,51),(57,24)])
              (.tip 1 []))
            (.tip 1 []))
          (.tip 1 [])
          (.cut 16 ⟨965685,498467,0,0⟩
            (.cut 6 ⟨939027,547309,0,0⟩
              (.cut 51 ⟨916678,0,0,654028⟩
                (.tip 1 [(72,0),(170,51),(57,24)])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(72,0),(170,20),(57,24)]))
              (.cut 52 ⟨928096,0,0,643764⟩
                (.tip 1 [(170,51),(57,24)])
                (.tip 1 [])
                (.tip 1 [])
                (.cut 15 ⟨946474,542294,0,0⟩
                  (.tip 1 [(170,20),(57,15)])
                  (.tip 1 [(170,82),(57,24)])
                  (.tip 1 [])
                  (.tip 1 [])))
              (.tip 1 [])
              (.tip 1 []))
            (.cut 82 ⟨961831,0,0,632904⟩
              (.tip 1 [(170,82),(57,24)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(170,59),(57,22)]))
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])))

private theorem check0612_bc :
    ProductTree.inspect (row_bc :: subsetTable) ⟨227,72,202,170⟩ 486999103
      ⟨999999,999999,999999,999999⟩ tree0612_bc = true := by
  decide +kernel

private def tree0612_ad : Branch :=
  (.cut 98 ⟨747613,0,743222,0⟩
    (.cut 19 ⟨0,646571,779383,0⟩
      (.tip 1 [])
      (.cut 99 ⟨647613,0,880895,0⟩
        (.cut 88 ⟨0,0,872375,599069⟩
          (.tip 1 [])
          (.tip 1 [])
          (.cut 85 ⟨0,0,734910,705130⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(170,0)])
            (.tip 1 [(170,67),(32,23)]))
          (.cut 113 ⟨0,523992,944858,0⟩
            (.tip 1 [])
            (.cut 91 ⟨0,0,944369,564122⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(170,91)])
              (.tip 1 [(130,91),(72,114)]))
            (.tip 1 [(130,91),(72,72)])
            (.tip 1 [])))
        (.tip 1 [])
        (.cut 65 ⟨0,0,632300,749366⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(170,0)])
          (.cut 14 ⟨699111,0,848900,0⟩
            (.cut 78 ⟨0,0,842425,603841⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(72,23),(170,0)])
              (.tip 1 [(130,88),(72,23)]))
            (.tip 1 [])
            (.cut 13 ⟨720113,0,794566,0⟩
              (.cut 58 ⟨0,0,838192,621093⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(72,23),(170,0)])
                (.tip 1 [(130,58),(72,23)]))
              (.tip 1 [])
              (.tip 1 [(72,19),(170,0),(57,143)])
              (.tip 1 []))
            (.tip 1 [])))
        (.tip 1 []))
      (.cut 7 ⟨0,735046,684944,0⟩
        (.tip 1 [])
        (.tip 1 [(15,76),(170,0),(57,62)])
        (.tip 1 [(15,18),(170,0),(57,62)])
        (.tip 1 []))
      (.tip 1 []))
    (.tip 1 [])
    (.cut 174 ⟨866000,639208,0,0⟩
      (.cut 54 ⟨0,748167,628844,0⟩
        (.tip 1 [])
        (.tip 1 [(15,76),(170,0),(57,62)])
        (.tip 1 [(15,101),(170,0),(57,62)])
        (.tip 1 []))
      (.tip 1 [(170,0),(57,22)])
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 []))

private theorem check0612_ad :
    ProductTree.inspect (row_ad :: subsetTable) ⟨227,72,202,170⟩ 486999103
      ⟨999999,999999,999999,999999⟩ tree0612_ad = true := by
  decide +kernel

private def tree0612_cd : Branch :=
  (.cut 35 ⟨773745,0,721698,0⟩
    (.cut 56 ⟨0,617354,834559,0⟩
      (.tip 1 [])
      (.tip 1 [(170,0),(32,72)])
      (.tip 1 [(170,0),(32,13),(72,62)])
      (.tip 1 []))
    (.tip 1 [])
    (.cut 160 ⟨800001,689025,0,0⟩
      (.cut 62 ⟨707326,710150,0,0⟩
        (.tip 1 [(170,0),(72,62)])
        (.tip 1 [(170,0),(32,26),(72,62)])
        (.tip 1 [])
        (.tip 1 []))
      (.cut 64 ⟨750184,0,0,677549⟩
        (.tip 1 [(170,0)])
        (.tip 1 [])
        (.tip 1 [])
        (.cut 24 ⟨913140,0,602359,0⟩
          (.cut 50 ⟨885455,593491,0,0⟩
            (.cut 141 ⟨848000,0,681009,0⟩
              (.tip 1 [(170,0),(32,27),(72,53)])
              (.tip 1 [])
              (.tip 1 [(170,0),(32,36),(72,53)])
              (.tip 1 []))
            (.cut 30 ⟨861955,0,660563,0⟩
              (.tip 1 [(170,0),(32,36)])
              (.tip 1 [])
              (.tip 1 [(170,0),(32,31),(72,50)])
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])
          (.cut 50 ⟨886858,592090,0,0⟩
            (.tip 1 [(170,0),(72,53)])
            (.cut 16 ⟨968322,495830,0,0⟩
              (.cut 6 ⟨941765,544571,0,0⟩
                (.cut 52 ⟨921445,0,0,650416⟩
                  (.tip 1 [(170,51),(57,24)])
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [(170,20),(57,15)]))
                (.cut 8 ⟨965342,503452,0,0⟩
                  (.tip 1 [(170,82),(57,15)])
                  (.tip 1 [(170,82),(57,8)])
                  (.tip 1 [])
                  (.tip 1 []))
                (.tip 1 [])
                (.tip 1 []))
              (.cut 82 ⟨964539,0,0,630197⟩
                (.tip 1 [(170,82),(57,24)])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(170,89),(57,22)]))
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])))
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 []))

private theorem check0612_cd :
    ProductTree.inspect (row_cd :: subsetTable) ⟨227,72,202,170⟩ 486999103
      ⟨999999,999999,999999,999999⟩ tree0612_cd = true := by
  decide +kernel

private def tree0612_acd : Branch :=
  (.cut 98 ⟨747613,0,743222,0⟩
    (.cut 19 ⟨0,646571,779383,0⟩
      (.tip 1 [])
      (.tip 1 [(32,72),(170,0)])
      (.cut 74 ⟨0,801142,585606,0⟩
        (.tip 1 [])
        (.tip 1 [(15,18),(170,0),(57,62)])
        (.cut 62 ⟨670083,747391,0,0⟩
          (.tip 1 [(15,97),(170,0),(57,92)])
          (.tip 1 [(170,0),(57,62)])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 []))
    (.tip 1 [])
    (.cut 174 ⟨866000,639208,0,0⟩
      (.cut 104 ⟨673417,710847,0,0⟩
        (.cut 54 ⟨0,748167,628844,0⟩
          (.tip 1 [])
          (.tip 1 [(32,76),(170,0),(40,62)])
          (.tip 1 [(15,101),(170,0),(57,92)])
          (.tip 1 []))
        (.tip 1 [(15,76),(170,0),(57,57)])
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [(170,0),(57,22)])
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 []))

private theorem check0612_acd :
    ProductTree.inspect (row_acd :: subsetTable) ⟨227,72,202,170⟩ 486999103
      ⟨999999,999999,999999,999999⟩ tree0612_acd = true := by
  decide +kernel

private theorem sums0612 {x : Quad} (hv : Valid subsetTable x) (hx : x.LE ⟨999999,999999,999999,999999⟩)
    (hl : 486999103 ≤ Quad.dot ⟨227,72,202,170⟩ x) :
    1330000 ≤ x.a + x.b ∧
    1450000 ≤ x.a + x.c ∧
    1180000 ≤ x.b + x.c ∧
    1350000 ≤ x.a + x.d ∧
    1265000 ≤ x.c + x.d ∧
    2100000 ≤ x.a + x.c + x.d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    have hv' : Valid (row_ab :: subsetTable) x :=
      List.forall_mem_cons.mpr ⟨row_ab_holds hx h, hv⟩
    exact (not_lt_of_ge hl) (ProductTree.sound hv' hx check0612_ab)
  · by_contra! h
    have hv' : Valid (row_ac :: subsetTable) x :=
      List.forall_mem_cons.mpr ⟨row_ac_holds hx h, hv⟩
    exact (not_lt_of_ge hl) (ProductTree.sound hv' hx check0612_ac)
  · by_contra! h
    have hv' : Valid (row_bc :: subsetTable) x :=
      List.forall_mem_cons.mpr ⟨row_bc_holds hx h, hv⟩
    exact (not_lt_of_ge hl) (ProductTree.sound hv' hx check0612_bc)
  · by_contra! h
    have hv' : Valid (row_ad :: subsetTable) x :=
      List.forall_mem_cons.mpr ⟨row_ad_holds hx h, hv⟩
    exact (not_lt_of_ge hl) (ProductTree.sound hv' hx check0612_ad)
  · by_contra! h
    have hv' : Valid (row_cd :: subsetTable) x :=
      List.forall_mem_cons.mpr ⟨row_cd_holds hx h, hv⟩
    exact (not_lt_of_ge hl) (ProductTree.sound hv' hx check0612_cd)
  · by_contra! h
    have hv' : Valid (row_acd :: subsetTable) x :=
      List.forall_mem_cons.mpr ⟨row_acd_holds hx h, hv⟩
    exact (not_lt_of_ge hl) (ProductTree.sound hv' hx check0612_acd)

theorem Ord0612.levels_subsets {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, Slots.top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨0,6,1,2⟩) (hin : JointSlots.Input n ⟨0,6,1,2⟩) :
    1330000 ≤ (levels n).a + (levels n).b ∧
    1450000 ≤ (levels n).a + (levels n).c ∧
    1180000 ≤ (levels n).b + (levels n).c ∧
    1350000 ≤ (levels n).a + (levels n).d ∧
    1265000 ≤ (levels n).c + (levels n).d ∧
    2100000 ≤ (levels n).a + (levels n).c + (levels n).d :=
  sums0612 (subsetTable_valid hin) (levels_max (le_trans (by decide) hin.hn14))
    (Ord0612.main_bound hij hj hbad ht hd hw)

private def tree0216_ab : Branch :=
  (.cut 98 ⟨747613,0,743222,0⟩
    (.cut 85 ⟨0,0,736679,703363⟩
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(15,71),(57,108),(170,0)])
      (.cut 99 ⟨647613,0,880895,0⟩
        (.cut 77 ⟨0,596236,861774,0⟩
          (.tip 1 [])
          (.cut 113 ⟨0,525425,943425,0⟩
            (.tip 1 [])
            (.cut 91 ⟨0,0,944369,564123⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(72,67),(130,113)])
              (.tip 1 [(32,91),(170,114)]))
            (.tip 1 [(32,67),(170,72)])
            (.tip 1 []))
          (.tip 1 [(72,67),(170,0)])
          (.tip 1 []))
        (.tip 1 [])
        (.cut 54 ⟨0,748167,628844,0⟩
          (.tip 1 [])
          (.cut 78 ⟨0,0,842787,603479⟩
            (.tip 1 [])
            (.tip 1 [])
            (.cut 13 ⟨720113,0,794566,0⟩
              (.tip 1 [(72,67),(170,0)])
              (.tip 1 [])
              (.tip 1 [(15,75),(57,64),(170,0)])
              (.tip 1 []))
            (.cut 14 ⟨699111,0,848900,0⟩
              (.cut 2 ⟨0,631305,828474,0⟩
                (.tip 1 [])
                (.tip 1 [(32,88),(170,77)])
                (.tip 1 [(170,0)])
                (.tip 1 []))
              (.tip 1 [])
              (.tip 1 [(72,78),(57,13),(170,0)])
              (.tip 1 [])))
          (.tip 1 [(57,64),(170,0)])
          (.tip 1 []))
        (.tip 1 [])))
    (.tip 1 [])
    (.cut 62 ⟨707326,710148,0,0⟩
      (.tip 1 [(15,71),(57,108),(170,0)])
      (.cut 65 ⟨0,0,632300,749366⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(15,71),(57,82),(170,0)])
        (.tip 1 [(15,85),(57,82),(170,0)]))
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 []))

private theorem check0216_ab :
    ProductTree.inspect (row_ab :: subsetTable) ⟨227,170,202,72⟩ 486999103
      ⟨999999,999999,999999,999999⟩ tree0216_ab = true := by
  decide +kernel

private def tree0216_ac : Branch :=
  (.cut 104 ⟨673417,710847,0,0⟩
    (.cut 69 ⟨0,748771,627337,0⟩
      (.tip 1 [])
      (.cut 1 ⟨0,0,699137,733539⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 65 ⟨0,0,617176,764490⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(72,108),(155,62)])
          (.tip 1 [(72,65),(130,7),(40,62)]))
        (.cut 105 ⟨0,673997,757182,0⟩
          (.tip 1 [])
          (.tip 1 [(202,0)])
          (.tip 1 [(32,85),(170,76)])
          (.tip 1 [])))
      (.cut 100 ⟨0,844294,523159,0⟩
        (.tip 1 [])
        (.cut 61 ⟨0,0,569543,840007⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(98,9),(72,111)])
          (.tip 1 [(72,107),(130,101),(40,9)]))
        (.cut 115 ⟨0,903387,436494,0⟩
          (.tip 1 [])
          (.tip 1 [(98,106),(72,111)])
          (.tip 1 [(98,92),(72,111)])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 []))
    (.cut 13 ⟨720113,0,794566,0⟩
      (.cut 65 ⟨0,0,632300,749373⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(72,108),(155,62)])
        (.tip 1 [(202,0),(25,62)]))
      (.tip 1 [])
      (.cut 64 ⟨750184,0,0,677548⟩
        (.cut 65 ⟨0,0,632300,749367⟩
          (.tip 1 [])
          (.tip 1 [])
          (.cut 61 ⟨0,0,569543,840007⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(72,108),(155,62)])
            (.tip 1 [(72,64),(155,62)]))
          (.tip 1 [(25,64),(202,0)]))
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(25,82),(202,0)]))
      (.tip 1 []))
    (.tip 1 [])
    (.tip 1 []))

private theorem check0216_ac :
    ProductTree.inspect (row_ac :: subsetTable) ⟨227,170,202,72⟩ 486999103
      ⟨999999,999999,999999,999999⟩ tree0216_ac = true := by
  decide +kernel

private def tree0216_bc : Branch :=
  (.cut 26 ⟨791477,0,712812,0⟩
    (.tip 1 [(170,0),(72,108),(32,35)])
    (.tip 1 [])
    (.cut 116 ⟨779000,699974,0,0⟩
      (.tip 1 [(170,0),(72,108)])
      (.cut 137 ⟨851000,0,0,659990⟩
        (.tip 1 [(170,0),(72,108),(32,27)])
        (.tip 1 [])
        (.tip 1 [])
        (.cut 24 ⟨913140,0,602359,0⟩
          (.tip 1 [(170,0),(72,51),(32,36)])
          (.tip 1 [])
          (.cut 15 ⟨938722,550046,0,0⟩
            (.tip 1 [(170,0),(72,20),(32,24)])
            (.tip 1 [(72,82),(155,22)])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])))
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 []))

private theorem check0216_bc :
    ProductTree.inspect (row_bc :: subsetTable) ⟨227,170,202,72⟩ 486999103
      ⟨999999,999999,999999,999999⟩ tree0216_bc = true := by
  decide +kernel

private def tree0216_ad : Branch :=
  (.cut 69 ⟨0,748771,627337,0⟩
    (.tip 1 [])
    (.cut 98 ⟨747613,0,743222,0⟩
      (.cut 84 ⟨0,598843,852278,0⟩
        (.tip 1 [])
        (.cut 99 ⟨647613,0,880895,0⟩
          (.cut 91 ⟨0,0,937591,570900⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(170,72),(72,0)])
            (.cut 113 ⟨0,525425,943425,0⟩
              (.tip 1 [])
              (.tip 1 [(72,91),(130,114)])
              (.tip 1 [(32,91),(170,72)])
              (.tip 1 [])))
          (.tip 1 [])
          (.cut 14 ⟨699111,0,848900,0⟩
            (.tip 1 [(170,77),(72,0)])
            (.tip 1 [])
            (.tip 1 [(72,0),(155,13)])
            (.tip 1 []))
          (.tip 1 []))
        (.cut 19 ⟨0,647666,778285,0⟩
          (.tip 1 [])
          (.cut 13 ⟨720113,0,794566,0⟩
            (.cut 56 ⟨0,618097,833816,0⟩
              (.tip 1 [])
              (.tip 1 [(170,56),(72,0),(32,14)])
              (.tip 1 [(170,2),(72,0)])
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 [(170,19),(72,0),(32,143)])
            (.tip 1 []))
          (.cut 105 ⟨0,678375,752803,0⟩
            (.tip 1 [])
            (.tip 1 [(170,80),(72,0),(32,143)])
            (.tip 1 [(15,76),(72,0),(155,62)])
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 [])
      (.cut 28 ⟨879957,0,634126,0⟩
        (.cut 153 ⟨803000,687886,0,0⟩
          (.cut 35 ⟨775260,0,720183,0⟩
            (.cut 68 ⟨0,703212,720307,0⟩
              (.tip 1 [])
              (.tip 1 [(170,76),(72,0),(32,35)])
              (.tip 1 [(15,7),(72,0),(155,62)])
              (.tip 1 []))
            (.tip 1 [])
            (.cut 116 ⟨779000,699974,0,0⟩
              (.tip 1 [(15,7),(72,0),(155,62)])
              (.tip 1 [(72,0),(155,26)])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 []))
          (.cut 171 ⟨815001,0,698585,0⟩
            (.cut 26 ⟨791477,0,712812,0⟩
              (.tip 1 [(72,0),(155,35)])
              (.tip 1 [])
              (.tip 1 [(72,0),(155,32)])
              (.tip 1 []))
            (.tip 1 [])
            (.cut 185 ⟨854000,655968,0,0⟩
              (.tip 1 [(72,0),(155,53)])
              (.tip 1 [(72,0),(155,36)])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [])
        (.cut 50 ⟨885455,593491,0,0⟩
          (.tip 1 [(15,54),(72,0),(155,62)])
          (.tip 1 [(72,0),(155,22)])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 []))
    (.cut 104 ⟨673417,710847,0,0⟩
      (.cut 110 ⟨0,871348,491261,0⟩
        (.tip 1 [])
        (.tip 1 [(170,101),(72,0)])
        (.tip 1 [(15,115),(72,0),(155,92)])
        (.tip 1 []))
      (.cut 50 ⟨886858,592088,0,0⟩
        (.tip 1 [(72,0),(155,57)])
        (.tip 1 [(72,0),(155,22)])
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 []))

private theorem check0216_ad :
    ProductTree.inspect (row_ad :: subsetTable) ⟨227,170,202,72⟩ 486999103
      ⟨999999,999999,999999,999999⟩ tree0216_ad = true := by
  decide +kernel

private def tree0216_cd : Branch :=
  (.cut 104 ⟨673417,710847,0,0⟩
    (.cut 54 ⟨0,748165,628844,0⟩
      (.tip 1 [])
      (.cut 77 ⟨0,591108,866902,0⟩
        (.tip 1 [])
        (.tip 1 [(72,0),(130,72)])
        (.tip 1 [(72,0),(130,76),(40,62)])
        (.tip 1 []))
      (.cut 110 ⟨0,871349,491261,0⟩
        (.tip 1 [])
        (.tip 1 [(72,0),(130,101),(40,106)])
        (.tip 1 [(72,0),(170,92)])
        (.tip 1 []))
      (.tip 1 []))
    (.cut 98 ⟨747613,0,743222,0⟩
      (.cut 84 ⟨0,598842,852278,0⟩
        (.tip 1 [])
        (.cut 99 ⟨647613,0,880895,0⟩
          (.tip 1 [(72,0),(130,72)])
          (.tip 1 [])
          (.tip 1 [(72,0),(130,77)])
          (.tip 1 []))
        (.cut 19 ⟨0,646568,779383,0⟩
          (.tip 1 [])
          (.tip 1 [(72,0),(130,23)])
          (.tip 1 [(72,0),(130,76),(40,62)])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 [])
      (.cut 50 ⟨886858,592088,0,0⟩
        (.cut 146 ⟨833000,0,689801,0⟩
          (.cut 26 ⟨793061,0,711228,0⟩
            (.cut 35 ⟨773831,0,721612,0⟩
              (.tip 1 [(72,0),(130,76),(40,62)])
              (.tip 1 [])
              (.tip 2 [(144,0),(73,68),(187,26),(267,62)])
              (.tip 1 []))
            (.tip 1 [])
            (.cut 152 ⟨809000,685935,0,0⟩
              (.cut 155 ⟨791000,693150,0,0⟩
                (.tip 1 [(72,0),(170,62)])
                (.tip 1 [(72,0),(57,26),(170,46)])
                (.tip 1 [])
                (.tip 1 []))
              (.cut 168 ⟨821000,0,697220,0⟩
                (.tip 1 [(72,0),(130,32),(97,124)])
                (.tip 1 [])
                (.cut 123 ⟨824000,676336,0,0⟩
                  (.tip 1 [(72,0),(57,142),(170,122)])
                  (.tip 1 [(72,0),(130,39),(97,45)])
                  (.tip 1 [])
                  (.tip 1 []))
                (.tip 1 []))
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 []))
          (.tip 1 [])
          (.cut 119 ⟨845000,661035,0,0⟩
            (.cut 126 ⟨816838,683036,0,0⟩
              (.tip 1 [(72,0),(170,62)])
              (.cut 177 ⟨833000,669200,0,0⟩
                (.tip 1 [(72,0),(170,45)])
                (.tip 1 [(72,0),(130,27),(97,43)])
                (.tip 1 [])
                (.tip 1 []))
              (.tip 1 [])
              (.tip 1 []))
            (.cut 30 ⟨861955,0,660563,0⟩
              (.cut 189 ⟨851000,0,675789,0⟩
                (.tip 1 [(72,0),(130,27),(97,11)])
                (.tip 1 [])
                (.tip 1 [(72,0),(130,36),(97,11)])
                (.tip 1 []))
              (.tip 1 [])
              (.cut 64 ⟨750184,0,0,677548⟩
                (.tip 1 [(72,0)])
                (.tip 1 [])
                (.tip 1 [])
                (.cut 175 ⟨869000,631571,0,0⟩
                  (.tip 1 [(72,0),(130,38),(97,11)])
                  (.tip 1 [(72,0),(130,31),(97,50)])
                  (.tip 1 [])
                  (.tip 1 [])))
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 []))
        (.cut 24 ⟨913140,0,602359,0⟩
          (.cut 189 ⟨851000,0,675789,0⟩
            (.tip 1 [(72,0),(130,27)])
            (.tip 1 [])
            (.tip 1 [(72,0),(130,36),(97,50)])
            (.tip 1 []))
          (.tip 1 [])
          (.cut 15 ⟨946474,542294,0,0⟩
            (.tip 1 [(72,0),(57,24),(170,15)])
            (.tip 1 [(72,0),(57,24),(170,22)])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 []))
    (.tip 1 [])
    (.tip 1 []))

private theorem check0216_cd :
    ProductTree.inspect (row_cd :: subsetTable) ⟨227,170,202,72⟩ 486999103
      ⟨999999,999999,999999,999999⟩ tree0216_cd = true := by
  decide +kernel

private def tree0216_acd : Branch :=
  (.cut 104 ⟨673417,710847,0,0⟩
    (.cut 69 ⟨0,748771,627337,0⟩
      (.tip 1 [])
      (.cut 56 ⟨0,617354,834559,0⟩
        (.tip 1 [])
        (.cut 113 ⟨0,525425,943425,0⟩
          (.tip 1 [])
          (.tip 1 [(130,114),(72,0)])
          (.tip 1 [(130,72),(72,0)])
          (.tip 1 []))
        (.cut 80 ⟨0,662514,771257,0⟩
          (.tip 1 [])
          (.tip 1 [(130,80),(72,0)])
          (.tip 1 [(130,76),(72,0),(40,62)])
          (.tip 1 []))
        (.tip 1 []))
      (.cut 110 ⟨0,871348,491261,0⟩
        (.tip 1 [])
        (.tip 1 [(130,101),(72,0),(40,106)])
        (.tip 1 [(98,92),(72,111)])
        (.tip 1 []))
      (.tip 1 []))
    (.cut 98 ⟨747613,0,743222,0⟩
      (.cut 84 ⟨0,598842,852278,0⟩
        (.tip 1 [])
        (.cut 99 ⟨647613,0,880895,0⟩
          (.tip 1 [(130,72),(72,0)])
          (.tip 1 [])
          (.tip 1 [(130,77),(72,0)])
          (.tip 1 []))
        (.cut 19 ⟨0,646568,779383,0⟩
          (.tip 1 [])
          (.tip 1 [(130,23),(72,0)])
          (.cut 105 ⟨0,678375,752803,0⟩
            (.tip 1 [])
            (.tip 1 [(130,80),(72,0)])
            (.tip 1 [(130,76),(72,0),(40,62)])
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 [])
      (.cut 50 ⟨886858,592088,0,0⟩
        (.cut 171 ⟨815001,0,698585,0⟩
          (.cut 35 ⟨775260,0,720183,0⟩
            (.cut 68 ⟨0,701050,722469,0⟩
              (.tip 1 [])
              (.tip 1 [(130,76),(72,0)])
              (.tip 2 [(145,68),(115,35),(144,0),(195,62)])
              (.tip 1 []))
            (.tip 1 [])
            (.cut 155 ⟨791000,693150,0,0⟩
              (.cut 5 ⟨782833,697700,0,0⟩
                (.tip 1 [(72,0),(155,62)])
                (.tip 1 [(72,0),(155,12)])
                (.tip 1 [])
                (.tip 1 []))
              (.cut 164 ⟨803000,0,707813,0⟩
                (.tip 1 [(130,26),(72,0),(25,46)])
                (.tip 1 [])
                (.cut 166 ⟨809000,0,701735,0⟩
                  (.tip 1 [(72,0),(155,46)])
                  (.tip 1 [])
                  (.tip 1 [(130,32),(72,0),(25,46)])
                  (.tip 1 []))
                (.tip 1 []))
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 []))
          (.tip 1 [])
          (.cut 118 ⟨842000,663172,0,0⟩
            (.cut 152 ⟨809000,685935,0,0⟩
              (.cut 155 ⟨791000,693150,0,0⟩
                (.tip 1 [(72,0),(155,62)])
                (.tip 1 [(72,0),(155,46)])
                (.tip 1 [])
                (.tip 1 []))
              (.cut 182 ⟨828542,672822,0,0⟩
                (.tip 1 [(130,39),(72,0),(25,122)])
                (.tip 1 [(130,27),(72,0),(25,44)])
                (.tip 1 [])
                (.tip 1 []))
              (.tip 1 [])
              (.tip 1 []))
            (.cut 188 ⟨857000,0,666597,0⟩
              (.cut 139 ⟨842000,0,684524,0⟩
                (.tip 1 [(130,27),(72,0)])
                (.tip 1 [])
                (.tip 1 [(130,33),(72,0),(25,11)])
                (.tip 1 []))
              (.tip 1 [])
              (.cut 64 ⟨750184,0,0,677548⟩
                (.tip 1 [(72,0)])
                (.tip 1 [])
                (.tip 1 [])
                (.cut 174 ⟨866000,639208,0,0⟩
                  (.tip 1 [(130,38),(72,0),(25,11)])
                  (.tip 1 [(130,31),(72,0),(25,50)])
                  (.tip 1 [])
                  (.tip 1 [])))
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 []))
        (.cut 37 ⟨885314,0,629943,0⟩
          (.tip 1 [(130,36),(72,0)])
          (.tip 1 [])
          (.tip 1 [(72,0),(155,22)])
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 []))
    (.tip 1 [])
    (.tip 1 []))

private theorem check0216_acd :
    ProductTree.inspect (row_acd :: subsetTable) ⟨227,170,202,72⟩ 486999103
      ⟨999999,999999,999999,999999⟩ tree0216_acd = true := by
  decide +kernel

private theorem sums0216 {x : Quad} (hv : Valid subsetTable x) (hx : x.LE ⟨999999,999999,999999,999999⟩)
    (hl : 486999103 ≤ Quad.dot ⟨227,170,202,72⟩ x) :
    1330000 ≤ x.a + x.b ∧
    1450000 ≤ x.a + x.c ∧
    1180000 ≤ x.b + x.c ∧
    1350000 ≤ x.a + x.d ∧
    1265000 ≤ x.c + x.d ∧
    2100000 ≤ x.a + x.c + x.d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    have hv' : Valid (row_ab :: subsetTable) x :=
      List.forall_mem_cons.mpr ⟨row_ab_holds hx h, hv⟩
    exact (not_lt_of_ge hl) (ProductTree.sound hv' hx check0216_ab)
  · by_contra! h
    have hv' : Valid (row_ac :: subsetTable) x :=
      List.forall_mem_cons.mpr ⟨row_ac_holds hx h, hv⟩
    exact (not_lt_of_ge hl) (ProductTree.sound hv' hx check0216_ac)
  · by_contra! h
    have hv' : Valid (row_bc :: subsetTable) x :=
      List.forall_mem_cons.mpr ⟨row_bc_holds hx h, hv⟩
    exact (not_lt_of_ge hl) (ProductTree.sound hv' hx check0216_bc)
  · by_contra! h
    have hv' : Valid (row_ad :: subsetTable) x :=
      List.forall_mem_cons.mpr ⟨row_ad_holds hx h, hv⟩
    exact (not_lt_of_ge hl) (ProductTree.sound hv' hx check0216_ad)
  · by_contra! h
    have hv' : Valid (row_cd :: subsetTable) x :=
      List.forall_mem_cons.mpr ⟨row_cd_holds hx h, hv⟩
    exact (not_lt_of_ge hl) (ProductTree.sound hv' hx check0216_cd)
  · by_contra! h
    have hv' : Valid (row_acd :: subsetTable) x :=
      List.forall_mem_cons.mpr ⟨row_acd_holds hx h, hv⟩
    exact (not_lt_of_ge hl) (ProductTree.sound hv' hx check0216_acd)

theorem Ord0216.levels_subsets {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, Slots.top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨0,2,1,6⟩) (hin : JointSlots.Input n ⟨0,2,1,6⟩) :
    1330000 ≤ (levels n).a + (levels n).b ∧
    1450000 ≤ (levels n).a + (levels n).c ∧
    1180000 ≤ (levels n).b + (levels n).c ∧
    1350000 ≤ (levels n).a + (levels n).d ∧
    1265000 ≤ (levels n).c + (levels n).d ∧
    2100000 ≤ (levels n).a + (levels n).c + (levels n).d :=
  sums0216 (subsetTable_valid hin) (levels_max (le_trans (by decide) hin.hn14))
    (Ord0216.main_bound hij hj hbad ht hd hw)

end Erdos699.Peaks.Eight
