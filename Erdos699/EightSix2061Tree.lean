module

public import Erdos699.EightCommonWeights
public import Erdos699.EightSix2061Four
public import Erdos699.EightTwoProductTree

/-!
# Two polynomial inequalities and the final 2061 boxes

The first 78 rows come from the common estimates. The following 75 use
two-prime and arithmetic progression bounds. The last 22 follow from the
four-pole estimate. Each subbox is checked separately in the kernel.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Six2061
open Nine Nine.Combine TwoProductTree

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000

def ordinary : List Row := [
  ⟨⟨1,1,0,0⟩, ⟨658980,860142,0,0⟩, 1515354⟩,
  ⟨⟨1,1,0,0⟩, ⟨665317,836329,0,0⟩, 1499593⟩,
  ⟨⟨1,1,0,0⟩, ⟨655348,862747,0,0⟩, 1514519⟩,
  ⟨⟨1,1,0,0⟩, ⟨662836,844294,0,0⟩, 1504453⟩,
  ⟨⟨1,1,0,0⟩, ⟨660085,857704,0,0⟩, 1515972⟩,
  ⟨⟨1,1,0,0⟩, ⟨628775,915382,0,0⟩, 1538717⟩,
  ⟨⟨1,1,0,0⟩, ⟨647374,866454,0,0⟩, 1511652⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,846692,523888,0⟩, 1369862⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,847241,524227,0⟩, 1370102⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,938507,376681,0⟩, 1314373⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,864581,506635,0⟩, 1369982⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,936615,381716,0⟩, 1316668⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,819745,575944,0⟩, 1390863⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,852871,518198,0⟩, 1369504⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,937429,377841,0⟩, 1314427⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,912482,424368,0⟩, 1334217⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,956542,356769,0⟩, 1311596⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,855906,514412,0⟩, 1369228⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,914621,418347,0⟩, 1331351⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,944264,369378,0⟩, 1312762⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,883670,471485,0⟩, 1353724⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,953329,363401,0⟩, 1314315⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,934067,387444,0⟩, 1318441⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,838104,531982,0⟩, 1369375⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,843706,526114,0⟩, 1369253⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,845750,525743,0⟩, 1370314⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,855246,514372,0⟩, 1368821⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,908066,432615,0⟩, 1339109⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,924382,389696,0⟩, 1312944⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,939125,373842,0⟩, 1312719⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,850238,520637,0⟩, 1369967⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,885292,467081,0⟩, 1351943⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,909562,428298,0⟩, 1336116⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,886472,464560,0⟩, 1350889⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,917038,414214,0⟩, 1329661⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,862458,514808,0⟩, 1373938⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,854118,516047,0⟩, 1369573⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,917702,405164,0⟩, 1322341⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,848936,522371,0⟩, 1370064⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,904630,436494,0⟩, 1339880⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,868689,502295,0⟩, 1370060⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,826268,558674,0⟩, 1381623⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,835426,537968,0⟩, 1371288⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,871878,491261,0⟩, 1362608⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,873646,487569,0⟩, 1360827⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,878297,477910,0⟩, 1354430⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,892576,455919,0⟩, 1347620⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,897564,450825,0⟩, 1345803⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,901961,443185,0⟩, 1344070⟩,
  ⟨⟨0,1,0,1⟩, ⟨0,912221,0,812499⟩, 1723995⟩,
  ⟨⟨0,1,0,1⟩, ⟨0,915019,0,814992⟩, 1726217⟩,
  ⟨⟨0,1,0,1⟩, ⟨0,888901,0,835149⟩, 1722453⟩,
  ⟨⟨0,1,0,1⟩, ⟨0,947594,0,792435⟩, 1731781⟩,
  ⟨⟨0,1,0,1⟩, ⟨0,950501,0,794865⟩, 1734026⟩,
  ⟨⟨0,1,0,1⟩, ⟨0,955189,0,798785⟩, 1737646⟩,
  ⟨⟨0,1,0,1⟩, ⟨0,933229,0,799579⟩, 1727509⟩,
  ⟨⟨1,1,0,1⟩, ⟨442168,350409,0,879270⟩, 1671258⟩,
  ⟨⟨1,1,0,1⟩, ⟨504157,399535,0,878492⟩, 1749126⟩,
  ⟨⟨1,1,0,1⟩, ⟨566040,448576,0,794538⟩, 1808752⟩,
  ⟨⟨1,1,0,1⟩, ⟨602346,477348,0,756500⟩, 1835726⟩,
  ⟨⟨1,1,0,1⟩, ⟨586588,464860,0,765935⟩, 1816362⟩,
  ⟨⟨1,1,0,1⟩, ⟨632887,501551,0,734385⟩, 1866474⟩,
  ⟨⟨1,1,0,1⟩, ⟨501282,397256,0,867500⟩, 1745760⟩,
  ⟨⟨1,1,0,1⟩, ⟨651019,515920,0,723697⟩, 1887438⟩,
  ⟨⟨1,1,0,1⟩, ⟨641479,508360,0,727500⟩, 1876126⟩,
  ⟨⟨1,1,0,1⟩, ⟨625247,495496,0,739070⟩, 1859034⟩,
  ⟨⟨1,1,0,1⟩, ⟨644019,510373,0,725500⟩, 1879372⟩,
  ⟨⟨1,1,0,1⟩, ⟨619392,490857,0,742059⟩, 1849985⟩,
  ⟨⟨1,1,0,1⟩, ⟨615004,487379,0,753993⟩, 1853794⟩,
  ⟨⟨1,1,0,1⟩, ⟨494603,391963,0,816228⟩, 1699573⟩,
  ⟨⟨1,1,0,1⟩, ⟨530271,420230,0,803876⟩, 1750617⟩,
  ⟨⟨1,1,0,1⟩, ⟨656137,519976,0,716950⟩, 1889741⟩,
  ⟨⟨1,1,0,1⟩, ⟨640355,507469,0,732000⟩, 1878000⟩,
  ⟨⟨1,1,0,1⟩, ⟨574106,454968,0,780519⟩, 1809082⟩,
  ⟨⟨1,1,0,1⟩, ⟨472564,374498,0,958140⟩, 1758617⟩]

def table := CommonPeaks.combined ++ (ordinary ++ fourRows)

private def decision := TwoProductTree.inspect table
  ⟨71,91,34,83⟩ ⟨111,121,52,106⟩ 200999669 276999524

private theorem joinChecked {U : Quad} {i : ℕ} {v : Quad} {a b c d : ProofTree}
    (h : decide ((ProductTree.fetch table i).C ≤ (ProductTree.fetch table i).value v) = true)
    (ha : v.a = 0 ∨ decision ⟨v.a-1,U.b,U.c,U.d⟩ a = true)
    (hb : v.b = 0 ∨ decision ⟨U.a,v.b-1,U.c,U.d⟩ b = true)
    (hc : v.c = 0 ∨ decision ⟨U.a,U.b,v.c-1,U.d⟩ c = true)
    (hd : v.d = 0 ∨ decision ⟨U.a,U.b,U.c,v.d-1⟩ d = true) :
    decision U (.cut i v a b c d) = true := by
  simp only [decision, TwoProductTree.inspect, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  exact ⟨h, ha, hb, hc, hd⟩

private def block1 : ProofTree :=
  (.cut 34 ⟨0,0,617177,764490⟩
    (.tip false 1 [])
    (.tip false 1 [])
    (.cut 147 ⟨494367,391963,0,813248⟩
      (.tip true 1 [(106,5)])
      (.tip false 1 [(12,35),(71,5)])
      (.tip false 1 [])
      (.cut 137 ⟨602346,477348,0,756033⟩
        (.tip false 1 [(12,34),(71,1)])
        (.tip false 1 [(12,34),(71,41)])
        (.tip false 1 [])
        (.tip false 1 [(71,149)])))
    (.cut 69 ⟨0,662514,771258,0⟩
      (.tip false 1 [])
      (.cut 64 ⟨0,0,794234,680201⟩
        (.tip false 1 [])
        (.tip false 1 [])
        (.tip false 1 [(34,34),(49,149)])
        (.tip false 1 [(34,39)]))
      (.cut 139 ⟨632887,501551,0,732038⟩
        (.cut 19 ⟨0,0,698230,734441⟩
          (.tip false 1 [])
          (.tip false 1 [])
          (.tip false 1 [(34,34),(49,146)])
          (.tip false 1 [(34,16),(57,139)]))
        (.tip false 1 [(34,34),(49,146)])
        (.tip false 1 [])
        (.cut 14 ⟨0,703212,720307,0⟩
          (.tip false 1 [])
          (.tip false 1 [(13,67),(21,16),(70,149)])
          (.tip false 1 [(20,15),(71,149)])
          (.tip false 1 [])))
      (.tip false 1 [])))

private theorem block1Checked :
    decision ⟨672705,749391,999999,999999⟩ block1 = true := by
  decide +kernel

private def block2 : ProofTree :=
  (.cut 129 ⟨0,887306,0,835149⟩
    (.tip false 1 [])
    (.cut 61 ⟨0,0,462991,890067⟩
      (.tip false 1 [])
      (.tip false 1 [])
      (.cut 134 ⟨441583,350409,0,879270⟩
        (.cut 57 ⟨0,0,312255,974789⟩
          (.tip false 1 [])
          (.tip false 1 [])
          (.tip true 1 [(106,5)])
          (.cut 56 ⟨0,0,423497,924815⟩
            (.tip false 1 [])
            (.tip false 1 [])
            (.cut 58 ⟨0,874169,0,901392⟩
              (.tip false 1 [])
              (.cut 35 ⟨0,0,392385,959527⟩
                (.tip false 1 [])
                (.tip false 1 [])
                (.tip true 1 [(106,152)])
                (.tip true 1 [(106,152)]))
              (.tip false 1 [])
              (.tip true 1 [(106,58)]))
            (.cut 58 ⟨0,874169,0,901392⟩
              (.tip false 1 [])
              (.tip true 1 [(52,56),(54,134)])
              (.tip false 1 [])
              (.tip true 1 [(106,58)]))))
        (.tip true 1 [(106,5)])
        (.tip false 1 [])
        (.cut 140 ⟨482091,397256,0,866416⟩
          (.tip true 1 [(106,135)])
          (.tip false 1 [(71,135)])
          (.tip false 1 [])
          (.tip true 1 [(106,140)])))
      (.cut 32 ⟨0,828470,538381,0⟩
        (.tip false 1 [])
        (.cut 63 ⟨0,0,563874,849580⟩
          (.tip false 1 [])
          (.tip false 1 [])
          (.tip true 1 [(15,119),(106,135)])
          (.tip true 2 [(37,34),(67,30),(175,147)]))
        (.cut 104 ⟨0,855246,513576,0⟩
          (.tip false 1 [])
          (.cut 134 ⟨442168,350409,0,878685⟩
            (.tip true 1 [(52,62),(54,134)])
            (.tip false 1 [(34,62),(49,134)])
            (.tip false 1 [])
            (.tip true 1 [(15,120),(106,135)]))
          (.cut 134 ⟨442168,350409,0,878683⟩
            (.cut 122 ⟨0,873646,487182,0⟩
              (.tip false 1 [])
              (.tip true 1 [(52,33),(69,134)])
              (.tip true 1 [(52,123),(69,134)])
              (.tip false 1 []))
            (.tip false 1 [(12,61),(71,134)])
            (.tip false 1 [])
            (.cut 123 ⟨0,876521,477910,0⟩
              (.tip false 1 [])
              (.cut 121 ⟨0,871348,491261,0⟩
                (.tip false 1 [])
                (.cut 118 ⟨0,867766,502295,0⟩
                  (.tip false 1 [])
                  (.cut 88 ⟨0,864352,505631,0⟩
                    (.tip false 1 [])
                    (.tip true 1 [(15,113),(106,135)])
                    (.tip true 1 [(15,88),(106,135)])
                    (.tip false 1 []))
                  (.cut 140 ⟨482379,397256,0,866130⟩
                    (.cut 118 ⟨0,868689,501372,0⟩
                      (.tip false 1 [])
                      (.tip true 1 [(15,118),(106,135)])
                      (.tip true 1 [(15,118),(106,135)])
                      (.tip false 1 []))
                    (.tip false 1 [(71,135)])
                    (.tip false 1 [])
                    (.tip true 1 [(15,118),(106,140)]))
                  (.tip false 1 []))
                (.cut 122 ⟨0,873646,487182,0⟩
                  (.tip false 1 [])
                  (.tip true 1 [(15,121),(106,135)])
                  (.tip true 1 [(15,122),(106,135)])
                  (.tip false 1 []))
                (.tip false 1 []))
              (.cut 98 ⟨0,883670,470055,0⟩
                (.tip false 1 [])
                (.cut 98 ⟨0,882240,471485,0⟩
                  (.tip false 1 [])
                  (.cut 123 ⟨0,878297,476134,0⟩
                    (.tip false 1 [])
                    (.tip true 1 [(15,123),(106,135)])
                    (.cut 140 ⟨482380,397256,0,866132⟩
                      (.tip true 1 [(15,98),(106,135)])
                      (.tip false 1 [(71,135)])
                      (.tip false 1 [])
                      (.tip true 1 [(15,98),(106,140)]))
                    (.tip false 1 []))
                  (.tip true 1 [(15,98),(106,135)])
                  (.tip false 1 []))
                (.cut 109 ⟨0,885292,466652,0⟩
                  (.tip false 1 [])
                  (.cut 140 ⟨482378,397256,0,866129⟩
                    (.cut 109 ⟨0,884863,467081,0⟩
                      (.tip false 1 [])
                      (.cut 135 ⟨476778,399535,0,872819⟩
                        (.tip true 1 [(15,98),(106,135)])
                        (.tip false 1 [(71,135)])
                        (.tip false 1 [])
                        (.tip true 1 [(15,98),(106,135)]))
                      (.tip true 1 [(15,109),(106,135)])
                      (.tip false 1 []))
                    (.tip false 1 [(71,135)])
                    (.tip false 1 [])
                    (.tip true 1 [(15,109),(106,140)]))
                  (.cut 111 ⟨0,886384,464506,0⟩
                    (.tip false 1 [])
                    (.cut 140 ⟨482381,397256,0,866133⟩
                      (.cut 135 ⟨476780,399535,0,872818⟩
                        (.tip true 1 [(15,111),(106,135)])
                        (.tip false 1 [(71,135)])
                        (.tip false 1 [])
                        (.tip true 1 [(15,111),(106,135)]))
                      (.tip false 1 [(71,135)])
                      (.tip false 1 [])
                      (.tip true 1 [(15,111),(106,140)]))
                    (.cut 140 ⟨482380,397256,0,866131⟩
                      (.cut 135 ⟨476777,399535,0,872816⟩
                        (.tip true 1 [(15,111),(106,135)])
                        (.tip false 1 [(71,135)])
                        (.tip false 1 [])
                        (.tip true 1 [(15,111),(106,135)]))
                      (.tip false 1 [(71,135)])
                      (.tip false 1 [])
                      (.tip true 1 [(15,111),(106,140)]))
                    (.tip false 1 []))
                  (.tip false 1 []))
                (.tip false 1 []))
              (.tip false 1 [])))
          (.tip false 1 []))
        (.tip false 1 [])))
    (.tip false 1 [])
    (.cut 124 ⟨0,892576,455045,0⟩
      (.tip false 1 [])
      (.cut 102 ⟨0,843706,525548,0⟩
        (.tip false 1 [])
        (.cut 90 ⟨0,819745,571119,0⟩
          (.tip false 1 [])
          (.tip true 2 [(37,34),(67,30),(175,147)])
          (.tip true 1 [(52,119),(69,147)])
          (.tip false 1 []))
        (.cut 122 ⟨0,873646,487182,0⟩
          (.tip false 1 [])
          (.tip true 1 [(52,33),(69,147)])
          (.tip true 1 [(15,123),(106,147)])
          (.tip false 1 []))
        (.tip false 1 []))
      (.cut 133 ⟨0,933229,0,794281⟩
        (.tip false 1 [])
        (.cut 127 ⟨0,912221,0,811775⟩
          (.tip false 1 [])
          (.tip true 1 [(52,55),(69,147)])
          (.tip false 1 [])
          (.tip true 1 [(69,133),(52,55)]))
        (.tip false 1 [])
        (.cut 99 ⟨0,953329,360987,0⟩
          (.tip false 1 [])
          (.tip true 1 [(106,131),(15,55)])
          (.tip true 1 [(106,53),(15,94)])
          (.tip false 1 [])))
      (.tip false 1 [])))

private theorem block2Checked :
    decision ⟨494365,999999,626715,999999⟩ block2 = true := by
  decide +kernel

private def block3 : ProofTree :=
  (.tip false 1 [(12,35),(71,5)])

private theorem block3Checked :
    decision ⟨672705,391962,626715,999999⟩ block3 = true := by
  decide +kernel

private def block4 : ProofTree :=
  (.cut 32 ⟨0,828470,538381,0⟩
    (.tip false 1 [])
    (.cut 148 ⟨530271,420230,0,800118⟩
      (.tip true 2 [(37,34),(67,30),(175,148)])
      (.tip false 1 [(34,34),(49,148)])
      (.tip false 1 [])
      (.cut 51 ⟨0,801914,584834,0⟩
        (.tip false 1 [])
        (.cut 151 ⟨573596,454968,0,780519⟩
          (.cut 34 ⟨0,0,617176,764490⟩
            (.tip false 1 [])
            (.tip false 1 [])
            (.tip false 1 [(34,30),(57,136)])
            (.tip false 1 [(34,34)]))
          (.tip false 1 [(34,34),(49,151)])
          (.tip false 1 [])
          (.tip false 1 [(34,34),(49,138)]))
        (.cut 151 ⟨573598,454968,0,780519⟩
          (.cut 31 ⟨0,820119,560871,0⟩
            (.tip false 1 [])
            (.cut 136 ⟨566040,448576,0,794139⟩
              (.tip false 1 [(34,90),(57,136)])
              (.tip false 1 [(71,136)])
              (.tip false 1 [])
              (.tip false 1 [(34,90),(57,136)]))
            (.cut 136 ⟨566040,448576,0,794138⟩
              (.tip true 1 [(52,119),(69,136)])
              (.tip false 1 [(71,136)])
              (.tip false 1 [])
              (.tip false 1 [(34,119),(57,151)]))
            (.tip false 1 []))
          (.tip false 1 [(71,151)])
          (.tip false 1 [])
          (.cut 31 ⟨0,820119,560871,0⟩
            (.tip false 1 [])
            (.tip false 1 [(34,90),(57,138)])
            (.tip false 1 [(34,119),(57,138)])
            (.tip false 1 [])))
        (.tip false 1 [])))
    (.cut 45 ⟨537427,836146,0,754374⟩
      (.cut 95 ⟨0,855906,513323,0⟩
        (.tip false 1 [])
        (.tip true 1 [(15,120),(106,148)])
        (.cut 121 ⟨0,871348,491261,0⟩
          (.tip false 1 [])
          (.cut 148 ⟨527520,420230,0,802873⟩
            (.tip true 1 [(52,33),(69,148)])
            (.tip false 1 [(71,148)])
            (.tip false 1 [])
            (.tip true 1 [(52,33),(69,148)]))
          (.cut 148 ⟨527518,420230,0,802872⟩
            (.tip true 1 [(52,123),(69,148)])
            (.tip false 1 [(71,148)])
            (.tip false 1 [])
            (.tip true 1 [(15,123),(106,148)]))
          (.tip false 1 []))
        (.tip false 1 []))
      (.cut 136 ⟨566040,448576,0,794138⟩
        (.cut 148 ⟨530271,420230,0,800120⟩
          (.tip true 1 [(15,120),(106,148)])
          (.tip false 1 [(71,148)])
          (.tip false 1 [])
          (.tip true 1 [(52,120),(69,136)]))
        (.tip false 1 [(71,148)])
        (.tip false 1 [])
        (.cut 151 ⟨573596,454968,0,780519⟩
          (.tip true 1 [(52,120),(69,136)])
          (.tip false 1 [(71,151)])
          (.tip false 1 [])
          (.tip false 1 [(34,120),(57,138)])))
      (.tip false 1 [])
      (.cut 88 ⟨0,864581,505402,0⟩
        (.tip false 1 [])
        (.cut 104 ⟨0,855246,513576,0⟩
          (.tip false 1 [])
          (.tip false 1 [(34,120),(57,154)])
          (.tip false 1 [(34,113),(57,154)])
          (.tip false 1 []))
        (.cut 121 ⟨0,871878,490731,0⟩
          (.tip false 1 [])
          (.tip false 1 [(34,118),(57,153)])
          (.tip false 1 [(34,123),(57,153)])
          (.tip false 1 []))
        (.tip false 1 [])))
    (.tip false 1 []))

private theorem block4Checked :
    decision ⟨586587,878296,626715,813247⟩ block4 = true := by
  decide +kernel

private def block5 : ProofTree :=
  (.tip false 1 [(12,34),(71,41)])

private theorem block5Checked :
    decision ⟨672705,464859,626715,813247⟩ block5 = true := by
  decide +kernel

private def block6 : ProofTree :=
  (.cut 145 ⟨619392,490857,0,739738⟩
    (.cut 51 ⟨0,801914,584834,0⟩
      (.tip false 1 [])
      (.cut 137 ⟨602346,477348,0,756035⟩
        (.tip false 1 [(34,34),(49,137)])
        (.tip false 1 [(34,34),(49,137)])
        (.tip false 1 [])
        (.tip false 1 [(13,34),(21,30),(70,146)]))
      (.cut 137 ⟨602346,477348,0,756033⟩
        (.cut 31 ⟨0,820119,560871,0⟩
          (.tip false 1 [])
          (.tip false 1 [(34,90),(57,137)])
          (.tip false 1 [(34,119),(57,137)])
          (.tip false 1 []))
        (.tip false 1 [(71,137)])
        (.tip false 1 [])
        (.cut 31 ⟨0,820119,560871,0⟩
          (.tip false 1 [])
          (.tip false 1 [(34,90),(57,146)])
          (.tip false 1 [(34,119),(57,146)])
          (.tip false 1 [])))
      (.tip false 1 []))
    (.tip false 1 [(34,34),(49,146)])
    (.tip false 1 [])
    (.cut 51 ⟨0,801914,584834,0⟩
      (.tip false 1 [])
      (.cut 149 ⟨652818,519976,0,716950⟩
        (.cut 142 ⟨640269,508360,0,727500⟩
          (.tip false 1 [(20,30),(71,139)])
          (.tip false 1 [(71,139)])
          (.tip false 1 [])
          (.tip false 1 [(20,30),(71,141)]))
        (.tip false 1 [(71,149)])
        (.tip false 1 [])
        (.cut 149 ⟨656137,519976,0,713629⟩
          (.tip false 1 [(20,30),(71,149)])
          (.tip false 1 [(71,149)])
          (.tip false 1 [])
          (.cut 30 ⟨0,799727,609433,0⟩
            (.tip false 1 [])
            (.tip false 1 [(20,15),(71,22)])
            (.tip false 1 [(20,30),(71,22)])
            (.tip false 1 []))))
      (.cut 149 ⟨652817,519976,0,716950⟩
        (.cut 142 ⟨640268,508360,0,727500⟩
          (.cut 31 ⟨0,820119,560871,0⟩
            (.tip false 1 [])
            (.cut 90 ⟨0,816287,574577,0⟩
              (.tip false 1 [])
              (.tip false 1 [(34,40),(57,139)])
              (.tip false 1 [(34,90),(57,139)])
              (.tip false 1 []))
            (.cut 119 ⟨0,826268,555356,0⟩
              (.tip false 1 [])
              (.tip false 1 [(34,119),(57,139)])
              (.tip false 1 [(20,32),(71,139)])
              (.tip false 1 []))
            (.tip false 1 []))
          (.tip false 1 [(71,139)])
          (.tip false 1 [])
          (.cut 31 ⟨0,820119,560871,0⟩
            (.tip false 1 [])
            (.tip false 1 [(34,90),(57,141)])
            (.tip false 1 [(34,119),(57,141)])
            (.tip false 1 [])))
        (.tip false 1 [(71,149)])
        (.tip false 1 [])
        (.cut 31 ⟨0,820119,560871,0⟩
          (.tip false 1 [])
          (.cut 40 ⟨0,812620,576123,0⟩
            (.tip false 1 [])
            (.tip false 1 [(20,40),(71,149)])
            (.cut 22 ⟨670083,747391,0,0⟩
              (.tip false 1 [(34,90),(57,149)])
              (.tip false 1 [(71,149)])
              (.tip false 1 [])
              (.tip false 1 []))
            (.tip false 1 []))
          (.cut 149 ⟨656137,519976,0,713630⟩
            (.tip false 1 [(20,119),(71,149)])
            (.tip false 1 [(71,149)])
            (.tip false 1 [])
            (.cut 119 ⟨0,826268,555356,0⟩
              (.tip false 1 [])
              (.tip false 1 [(34,119),(57,10)])
              (.cut 32 ⟨0,827435,539416,0⟩
                (.tip false 1 [])
                (.tip false 1 [(20,32),(71,10)])
                (.tip false 1 [(20,32),(71,10)])
                (.tip false 1 []))
              (.tip false 1 [])))
          (.tip false 1 [])))
      (.tip false 1 [])))

private theorem block6Checked :
    decision ⟨672705,828469,626715,764916⟩ block6 = true := by
  decide +kernel

private def block7 : ProofTree :=
  (.cut 45 ⟨537427,836146,0,754374⟩
    (.tip true 1 [(52,33)])
    (.cut 137 ⟨602346,477348,0,756034⟩
      (.tip false 1 [(34,120),(57,137)])
      (.tip false 1 [(71,137)])
      (.tip false 1 [])
      (.tip false 1 [(20,120),(71,146)]))
    (.tip false 1 [])
    (.cut 156 ⟨600936,847500,0,727500⟩
      (.cut 104 ⟨0,855246,513576,0⟩
        (.tip false 1 [])
        (.cut 116 ⟨0,848837,521228,0⟩
          (.tip false 1 [])
          (.tip false 1 [(34,120),(57,154)])
          (.tip false 1 [(34,91),(57,154)])
          (.tip false 1 []))
        (.cut 153 ⟨577311,867000,0,735000⟩
          (.tip false 1 [(34,33)])
          (.cut 154 ⟨579511,846000,0,750000⟩
            (.tip false 1 [(34,33)])
            (.tip false 1 [])
            (.tip false 1 [])
            (.cut 88 ⟨0,864119,505864,0⟩
              (.tip false 1 [])
              (.tip false 1 [(34,113)])
              (.tip false 1 [(34,88),(57,155)])
              (.tip false 1 [])))
          (.tip false 1 [])
          (.tip false 1 [(34,33),(57,155)]))
        (.tip false 1 []))
      (.cut 102 ⟨0,843140,526114,0⟩
        (.tip false 1 [])
        (.cut 101 ⟨0,838104,531272,0⟩
          (.tip false 1 [])
          (.tip false 1 [(20,120),(71,146)])
          (.cut 146 ⟨615004,487379,0,751413⟩
            (.tip false 1 [(20,101),(71,146)])
            (.tip false 1 [(71,146)])
            (.tip false 1 [])
            (.tip false 1 [(20,101),(71,145)]))
          (.tip false 1 []))
        (.cut 146 ⟨615004,487379,0,751413⟩
          (.cut 85 ⟨0,846480,523383,0⟩
            (.tip false 1 [])
            (.tip false 1 [(20,103),(71,146)])
            (.cut 86 ⟨0,847241,522862,0⟩
              (.tip false 1 [])
              (.tip false 1 [(20,86),(71,146)])
              (.tip false 1 [(20,86),(71,146)])
              (.tip false 1 []))
            (.tip false 1 []))
          (.tip false 1 [(71,146)])
          (.tip false 1 [])
          (.cut 154 ⟨579511,846000,0,750000⟩
            (.tip false 1 [(34,86)])
            (.cut 103 ⟨0,845511,524804,0⟩
              (.tip false 1 [])
              (.tip false 1 [(20,103),(71,145)])
              (.cut 86 ⟨0,845876,524227,0⟩
                (.tip false 1 [])
                (.tip false 1 [(20,103),(71,145)])
                (.tip false 1 [(20,86),(71,145)])
                (.tip false 1 []))
              (.tip false 1 []))
            (.tip false 1 [])
            (.cut 85 ⟨0,846480,523383,0⟩
              (.tip false 1 [])
              (.tip false 1 [(20,103),(71,145)])
              (.tip false 1 [(20,86),(71,145)])
              (.tip false 1 []))))
        (.tip false 1 []))
      (.tip false 1 [])
      (.cut 88 ⟨0,864581,505402,0⟩
        (.tip false 1 [])
        (.cut 104 ⟨0,855246,513576,0⟩
          (.tip false 1 [])
          (.tip false 1 [(34,120),(57,158)])
          (.tip false 1 [(34,113),(57,158)])
          (.tip false 1 []))
        (.cut 121 ⟨0,871878,490731,0⟩
          (.tip false 1 [])
          (.tip false 1 [(34,118),(57,155)])
          (.tip false 1 [(34,123),(57,155)])
          (.tip false 1 []))
        (.tip false 1 []))))

private theorem block7Checked :
    decision ⟨619391,878296,538380,764916⟩ block7 = true := by
  decide +kernel

private def block8 : ProofTree :=
  (.tip false 1 [(71,146)])

private theorem block8Checked :
    decision ⟨672705,490856,538380,764916⟩ block8 = true := by
  decide +kernel

private def block9 : ProofTree :=
  (.cut 88 ⟨0,864581,505402,0⟩
    (.tip false 1 [])
    (.tip false 1 [(34,113)])
    (.cut 121 ⟨0,871878,490731,0⟩
      (.tip false 1 [])
      (.tip false 1 [(34,118),(57,153)])
      (.tip false 1 [(34,123),(57,153)])
      (.tip false 1 []))
    (.tip false 1 []))

private theorem block9Checked :
    decision ⟨600935,878296,538380,739737⟩ block9 = true := by
  decide +kernel

private def block10 : ProofTree :=
  (.cut 142 ⟨641479,508360,0,726289⟩
    (.cut 139 ⟨632699,501551,0,732228⟩
      (.cut 102 ⟨0,843140,526114,0⟩
        (.tip false 1 [])
        (.cut 101 ⟨0,838104,531272,0⟩
          (.tip false 1 [])
          (.tip false 1 [(20,120),(71,139)])
          (.tip false 1 [(20,101),(71,139)])
          (.tip false 1 []))
        (.cut 143 ⟨625247,495496,0,738293⟩
          (.tip false 1 [(34,86),(57,143)])
          (.tip false 1 [(71,143)])
          (.tip false 1 [])
          (.cut 85 ⟨0,846480,523383,0⟩
            (.tip false 1 [])
            (.tip false 1 [(20,103),(71,139)])
            (.tip false 1 [(20,86),(71,139)])
            (.tip false 1 [])))
        (.tip false 1 []))
      (.tip false 1 [(71,139)])
      (.tip false 1 [])
      (.cut 102 ⟨0,843140,526114,0⟩
        (.tip false 1 [])
        (.cut 101 ⟨0,838104,531272,0⟩
          (.tip false 1 [])
          (.tip false 1 [(34,120),(57,150)])
          (.tip false 1 [(20,101),(71,150)])
          (.tip false 1 []))
        (.cut 142 ⟨640268,508360,0,727500⟩
          (.cut 85 ⟨0,846480,523383,0⟩
            (.tip false 1 [])
            (.cut 86 ⟨0,845876,524227,0⟩
              (.tip false 1 [])
              (.tip false 1 [(20,103),(71,150)])
              (.tip false 1 [(20,86),(71,150)])
              (.tip false 1 []))
            (.cut 139 ⟨632887,501551,0,732037⟩
              (.tip false 1 [(34,86),(57,139)])
              (.tip false 1 [(71,139)])
              (.tip false 1 [])
              (.cut 86 ⟨0,847241,522862,0⟩
                (.tip false 1 [])
                (.tip false 1 [(20,86),(71,150)])
                (.tip false 1 [(20,86),(71,150)])
                (.tip false 1 [])))
            (.tip false 1 []))
          (.tip false 1 [(71,150)])
          (.tip false 1 [])
          (.tip false 1 [(34,86),(57,142)]))
        (.tip false 1 [])))
    (.tip false 1 [(71,139)])
    (.tip false 1 [])
    (.cut 149 ⟨652816,519976,0,716950⟩
      (.cut 102 ⟨0,843140,526114,0⟩
        (.tip false 1 [])
        (.cut 101 ⟨0,838104,531272,0⟩
          (.tip false 1 [])
          (.tip false 1 [(20,120),(71,141)])
          (.cut 141 ⟨648729,515920,0,722793⟩
            (.cut 144 ⟨644019,510373,0,724982⟩
              (.tip false 1 [(20,101),(71,144)])
              (.tip false 1 [(71,144)])
              (.tip false 1 [])
              (.tip false 1 [(20,101),(71,141)]))
            (.tip false 1 [(71,141)])
            (.tip false 1 [])
            (.tip false 1 [(20,101),(71,141)]))
          (.tip false 1 []))
        (.cut 144 ⟨644019,510373,0,724982⟩
          (.tip false 1 [(34,86),(57,144)])
          (.tip false 1 [(71,144)])
          (.tip false 1 [])
          (.cut 166 ⟨643777,846500,0,713500⟩
            (.tip false 1 [(34,86)])
            (.cut 141 ⟨649432,515920,0,722087⟩
              (.cut 86 ⟨0,845876,524227,0⟩
                (.tip false 1 [])
                (.cut 103 ⟨0,845421,524894,0⟩
                  (.tip false 1 [])
                  (.tip false 1 [(20,103),(71,141)])
                  (.tip false 1 [(20,103),(71,141)])
                  (.tip false 1 []))
                (.cut 85 ⟨0,846265,523598,0⟩
                  (.tip false 1 [])
                  (.tip false 1 [(20,86),(71,141)])
                  (.tip false 1 [(20,85),(71,141)])
                  (.tip false 1 []))
                (.tip false 1 []))
              (.tip false 1 [(71,141)])
              (.tip false 1 [])
              (.cut 86 ⟨0,845876,524227,0⟩
                (.tip false 1 [])
                (.cut 103 ⟨0,845421,524894,0⟩
                  (.tip false 1 [])
                  (.tip false 1 [(20,103),(71,141)])
                  (.tip false 1 [(20,103),(71,141)])
                  (.tip false 1 []))
                (.cut 85 ⟨0,846265,523598,0⟩
                  (.tip false 1 [])
                  (.tip false 1 [(20,86),(71,141)])
                  (.tip false 1 [(20,85),(71,141)])
                  (.tip false 1 []))
                (.tip false 1 [])))
            (.tip false 1 [])
            (.tip false 1 [(34,86)])))
        (.tip false 1 []))
      (.tip false 1 [(71,149)])
      (.tip false 1 [])
      (.cut 102 ⟨0,843140,526114,0⟩
        (.tip false 1 [])
        (.cut 101 ⟨0,838104,531272,0⟩
          (.tip false 1 [])
          (.tip false 1 [(20,120),(71,149)])
          (.cut 149 ⟨656137,519976,0,713630⟩
            (.tip false 1 [(20,101),(71,149)])
            (.tip false 1 [(71,149)])
            (.tip false 1 [])
            (.cut 81 ⟨662169,842285,0,0⟩
              (.tip false 1 [(20,101),(71,81)])
              (.tip false 1 [(20,101),(71,81)])
              (.tip false 1 [])
              (.tip false 1 [])))
          (.tip false 1 []))
        (.cut 149 ⟨656137,519976,0,713630⟩
          (.tip false 1 [(20,86),(71,149)])
          (.tip false 1 [(71,149)])
          (.tip false 1 [])
          (.cut 85 ⟨0,846480,523383,0⟩
            (.tip false 1 [])
            (.cut 81 ⟨660293,844161,0,0⟩
              (.tip false 1 [(34,103),(57,81)])
              (.tip false 1 [(20,102),(71,81)])
              (.tip false 1 [])
              (.tip false 1 []))
            (.cut 81 ⟨660160,844294,0,0⟩
              (.cut 166 ⟨643777,846500,0,713500⟩
                (.tip false 1 [(34,86)])
                (.tip false 1 [(34,85),(57,149)])
                (.tip false 1 [])
                (.tip false 1 [(34,86),(57,81)]))
              (.tip false 1 [(71,81)])
              (.tip false 1 [])
              (.tip false 1 []))
            (.tip false 1 [])))
        (.tip false 1 []))))

private theorem block10Checked :
    decision ⟨663264,847499,538380,739737⟩ block10 = true := by
  decide +kernel

private def block11 : ProofTree :=
  (.cut 149 ⟨652817,519976,0,716950⟩
    (.cut 101 ⟨0,838104,531272,0⟩
      (.tip false 1 [])
      (.cut 120 ⟨0,835426,535863,0⟩
        (.tip false 1 [])
        (.tip false 1 [(20,120),(71,141)])
        (.tip false 1 [(20,101),(71,141)])
        (.tip false 1 []))
      (.cut 144 ⟨644019,510373,0,724982⟩
        (.tip false 1 [(20,102),(71,142)])
        (.tip false 1 [(71,142)])
        (.tip false 1 [])
        (.cut 141 ⟨649435,515920,0,722089⟩
          (.tip false 1 [(20,102),(71,141)])
          (.tip false 1 [(71,141)])
          (.tip false 1 [])
          (.tip false 1 [(20,102),(71,141)])))
      (.tip false 1 []))
    (.tip false 1 [(71,149)])
    (.tip false 1 [])
    (.cut 101 ⟨0,838104,531272,0⟩
      (.tip false 1 [])
      (.tip false 1 [(20,120),(71,149)])
      (.cut 149 ⟨656137,519976,0,713629⟩
        (.tip false 1 [(20,102),(71,149)])
        (.tip false 1 [(71,149)])
        (.tip false 1 [])
        (.cut 81 ⟨661851,842603,0,0⟩
          (.tip false 1 [(20,102),(71,81)])
          (.tip false 1 [(20,101),(71,81)])
          (.tip false 1 [])
          (.tip false 1 [])))
      (.tip false 1 [])))

private theorem block11Checked :
    decision ⟨663264,843705,538380,727499⟩ block11 = true := by
  decide +kernel

private def block12 : ProofTree :=
  (.cut 118 ⟨0,868689,501372,0⟩
    (.tip false 1 [])
    (.tip false 1 [(34,33),(57,155)])
    (.tip false 1 [(34,123),(57,155)])
    (.tip false 1 []))

private theorem block12Checked :
    decision ⟨615110,878296,525547,727499⟩ block12 = true := by
  decide +kernel

private def block13 : ProofTree :=
  (.cut 108 ⟨0,850238,519730,0⟩
    (.tip false 1 [])
    (.cut 162 ⟨641725,848500,0,712500⟩
      (.cut 116 ⟨0,848682,521383,0⟩
        (.tip false 1 [])
        (.tip false 1 [(34,86),(57,142)])
        (.tip false 1 [(20,108),(71,142)])
        (.tip false 1 []))
      (.cut 86 ⟨0,847241,522862,0⟩
        (.tip false 1 [])
        (.tip false 1 [(34,86),(57,142)])
        (.tip false 1 [(20,116),(71,142)])
        (.tip false 1 []))
      (.tip false 1 [])
      (.tip false 1 [(34,86),(57,165)]))
    (.cut 161 ⟨638117,852000,0,711000⟩
      (.cut 114 ⟨0,853598,515976,0⟩
        (.tip false 1 [])
        (.tip false 1 [(34,91)])
        (.cut 104 ⟨0,854450,514372,0⟩
          (.tip false 1 [])
          (.tip false 1 [(34,114)])
          (.tip false 1 [(34,104)])
          (.tip false 1 []))
        (.tip false 1 []))
      (.cut 162 ⟨641725,848500,0,712500⟩
        (.cut 91 ⟨0,851395,518110,0⟩
          (.tip false 1 [])
          (.cut 91 ⟨0,851307,518198,0⟩
            (.tip false 1 [])
            (.tip false 1 [(20,91),(71,142)])
            (.tip false 1 [(20,91),(71,142)])
            (.tip false 1 []))
          (.tip false 1 [(20,91),(71,142)])
          (.tip false 1 []))
        (.tip false 1 [(71,142)])
        (.tip false 1 [])
        (.tip false 1 [(34,91),(57,165)]))
      (.tip false 1 [])
      (.tip false 1 [(34,91),(57,164)]))
    (.tip false 1 []))

private theorem block13Checked :
    decision ⟨643776,854999,525547,727499⟩ block13 = true := by
  decide +kernel

private def block14 : ProofTree :=
  (.cut 149 ⟨652818,519976,0,716950⟩
    (.cut 144 ⟨644019,510373,0,724983⟩
      (.tip false 1 [(20,103),(71,142)])
      (.tip false 1 [(71,142)])
      (.tip false 1 [])
      (.cut 141 ⟨649434,515920,0,722088⟩
        (.cut 85 ⟨0,845975,523888,0⟩
          (.tip false 1 [])
          (.cut 103 ⟨0,845647,524668,0⟩
            (.tip false 1 [])
            (.tip false 1 [(20,103),(71,141)])
            (.tip false 1 [(20,103),(71,141)])
            (.tip false 1 []))
          (.cut 141 ⟨647875,515920,0,723650⟩
            (.tip false 1 [(34,85),(57,141)])
            (.tip false 1 [(71,141)])
            (.tip false 1 [])
            (.tip false 1 [(20,85),(71,141)]))
          (.tip false 1 []))
        (.tip false 1 [(71,141)])
        (.tip false 1 [])
        (.cut 85 ⟨0,845975,523888,0⟩
          (.tip false 1 [])
          (.cut 103 ⟨0,845647,524668,0⟩
            (.tip false 1 [])
            (.tip false 1 [(20,103),(71,141)])
            (.tip false 1 [(20,103),(71,141)])
            (.tip false 1 []))
          (.cut 141 ⟨650993,515920,0,720527⟩
            (.tip false 1 [(20,85),(71,141)])
            (.tip false 1 [(71,141)])
            (.tip false 1 [])
            (.tip false 1 [(34,85),(57,141)]))
          (.tip false 1 []))))
    (.tip false 1 [(71,149)])
    (.tip false 1 [])
    (.cut 149 ⟨656137,519976,0,713629⟩
      (.tip false 1 [(20,103),(71,149)])
      (.tip false 1 [(71,149)])
      (.tip false 1 [])
      (.cut 81 ⟨660282,844172,0,0⟩
        (.tip false 1 [(34,103),(57,81)])
        (.tip false 1 [(20,102),(71,81)])
        (.tip false 1 [])
        (.tip false 1 []))))

private theorem block14Checked :
    decision ⟨663264,846499,525547,727499⟩ block14 = true := by
  decide +kernel

private def block15 : ProofTree :=
  (.cut 108 ⟨0,850238,519730,0⟩
    (.tip false 1 [])
    (.cut 86 ⟨0,847241,522862,0⟩
      (.tip false 1 [])
      (.cut 85 ⟨0,846445,523418,0⟩
        (.tip false 1 [])
        (.tip false 1 [(20,103),(71,81)])
        (.cut 81 ⟨660160,844294,0,0⟩
          (.tip false 1 [(34,86),(57,81)])
          (.tip false 1 [(71,81)])
          (.tip false 1 [])
          (.tip false 1 []))
        (.tip false 1 []))
      (.cut 165 ⟨643731,849000,0,712000⟩
        (.tip false 1 [(34,116),(57,162)])
        (.cut 81 ⟨660160,844294,0,0⟩
          (.cut 163 ⟨642625,847500,0,713000⟩
            (.tip false 1 [(34,116),(57,162)])
            (.tip false 1 [(20,86),(71,81)])
            (.tip false 1 [])
            (.cut 162 ⟨641725,848500,0,712500⟩
              (.tip false 1 [(34,116)])
              (.cut 116 ⟨0,848147,521918,0⟩
                (.tip false 1 [])
                (.tip false 1 [(34,116),(57,81)])
                (.tip false 1 [(34,116),(57,81)])
                (.tip false 1 []))
              (.tip false 1 [])
              (.cut 116 ⟨0,848511,521554,0⟩
                (.tip false 1 [])
                (.tip false 1 [(34,116),(57,81)])
                (.tip false 1 [(34,116),(57,81)])
                (.tip false 1 []))))
          (.tip false 1 [(71,81)])
          (.tip false 1 [])
          (.tip false 1 []))
        (.tip false 1 [])
        (.cut 108 ⟨0,849386,520582,0⟩
          (.tip false 1 [])
          (.cut 81 ⟨660160,844294,0,0⟩
            (.tip false 1 [(34,116),(57,81)])
            (.tip false 1 [(71,81)])
            (.tip false 1 [])
            (.tip false 1 []))
          (.cut 81 ⟨660160,844294,0,0⟩
            (.cut 174 ⟨651717,850000,0,711000⟩
              (.tip false 1 [(34,108)])
              (.tip false 1 [(34,108),(57,81)])
              (.tip false 1 [])
              (.tip false 1 [(34,108),(57,81)]))
            (.tip false 1 [(71,81)])
            (.tip false 1 [])
            (.tip false 1 []))
          (.tip false 1 [])))
      (.tip false 1 []))
    (.cut 174 ⟨651717,850000,0,711000⟩
      (.tip false 1 [(34,91),(57,161)])
      (.cut 165 ⟨643731,849000,0,712000⟩
        (.tip false 1 [(71,162)])
        (.cut 162 ⟨641725,848500,0,712500⟩
          (.tip false 1 [])
          (.cut 81 ⟨660160,844294,0,0⟩
            (.tip false 1 [(71,163)])
            (.tip false 1 [(71,81)])
            (.tip false 1 [])
            (.tip false 1 []))
          (.tip false 1 [])
          (.tip false 1 [(71,81)]))
        (.tip false 1 [])
        (.cut 81 ⟨660160,844294,0,0⟩
          (.tip false 1 [(71,81)])
          (.tip false 1 [(71,81)])
          (.tip false 1 [])
          (.tip false 1 [])))
      (.tip false 1 [])
      (.cut 168 ⟨648259,853000,0,709500⟩
        (.tip false 1 [(34,91),(57,164)])
        (.cut 81 ⟨660160,844294,0,0⟩
          (.cut 171 ⟨648711,852000,0,710000⟩
            (.tip false 1 [(34,91)])
            (.cut 173 ⟨649635,851000,0,710500⟩
              (.tip false 1 [(34,91)])
              (.tip false 1 [(20,108),(71,81)])
              (.tip false 1 [])
              (.cut 91 ⟨0,851395,518110,0⟩
                (.tip false 1 [])
                (.tip false 1 [(34,91),(57,81)])
                (.tip false 1 [(34,91),(57,81)])
                (.tip false 1 [])))
            (.tip false 1 [])
            (.cut 91 ⟨0,852123,517382,0⟩
              (.tip false 1 [])
              (.tip false 1 [(34,91),(57,81)])
              (.tip false 1 [(34,91),(57,81)])
              (.tip false 1 [])))
          (.tip false 1 [(71,81)])
          (.tip false 1 [])
          (.tip false 1 []))
        (.tip false 1 [])
        (.cut 91 ⟨0,852871,516634,0⟩
          (.tip false 1 [])
          (.cut 81 ⟨660160,844294,0,0⟩
            (.tip false 1 [(34,91),(57,81)])
            (.tip false 1 [(71,81)])
            (.tip false 1 [])
            (.tip false 1 []))
          (.cut 81 ⟨660160,844294,0,0⟩
            (.cut 104 ⟨0,854450,514372,0⟩
              (.tip false 1 [])
              (.cut 167 ⟨648150,854000,0,709000⟩
                (.tip false 1 [(34,114),(57,164)])
                (.cut 114 ⟨0,853712,515862,0⟩
                  (.tip false 1 [])
                  (.cut 114 ⟨0,853527,516047,0⟩
                    (.tip false 1 [])
                    (.tip false 1 [(20,91),(71,81)])
                    (.tip false 1 [(34,114),(57,81)])
                    (.tip false 1 []))
                  (.cut 164 ⟨642725,853900,0,709450⟩
                    (.tip false 1 [(34,114)])
                    (.tip false 1 [(34,114),(57,81)])
                    (.tip false 1 [])
                    (.tip false 1 [(34,114),(57,81)]))
                  (.tip false 1 []))
                (.tip false 1 [])
                (.cut 114 ⟨0,854040,515534,0⟩
                  (.tip false 1 [])
                  (.tip false 1 [(34,114),(57,81)])
                  (.tip false 1 [(34,114),(57,81)])
                  (.tip false 1 [])))
              (.cut 167 ⟨648150,854000,0,709000⟩
                (.tip false 1 [(34,104),(57,164)])
                (.tip false 1 [(71,164)])
                (.tip false 1 [])
                (.tip false 1 [(34,104),(57,81)]))
              (.tip false 1 []))
            (.tip false 1 [(71,81)])
            (.tip false 1 [])
            (.tip false 1 []))
          (.tip false 1 []))))
    (.tip false 1 []))

private theorem block15Checked :
    decision ⟨663264,854999,525547,713499⟩ block15 = true := by
  decide +kernel

private def block16 : ProofTree :=
  (.cut 166 ⟨643777,846500,0,713500⟩ block13 block14 (.tip false 1 []) block15)

private theorem block16Checked :
    decision ⟨663264,854999,525547,727499⟩ block16 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block13Checked)
    (Or.inr block14Checked)
    (Or.inl rfl)
    (Or.inr block15Checked)

private def block17 : ProofTree :=
  (.cut 165 ⟨643731,849000,0,712000⟩
    (.tip false 1 [(34,91),(57,161)])
    (.cut 81 ⟨660160,844294,0,0⟩
      (.cut 85 ⟨0,846692,523171,0⟩
        (.tip false 1 [])
        (.cut 85 ⟨0,846046,523817,0⟩
          (.tip false 1 [])
          (.tip false 1 [(20,103),(71,149)])
          (.tip false 1 [(20,85),(71,149)])
          (.tip false 1 []))
        (.cut 163 ⟨642625,847500,0,713000⟩
          (.tip false 1 [(34,116),(57,162)])
          (.cut 166 ⟨643777,846500,0,713500⟩
            (.tip false 1 [(34,86)])
            (.tip false 1 [(71,149)])
            (.tip false 1 [])
            (.tip false 1 [(34,86),(57,81)]))
          (.tip false 1 [])
          (.cut 162 ⟨641725,848500,0,712500⟩
            (.tip false 1 [(34,116)])
            (.cut 116 ⟨0,848063,522002,0⟩
              (.tip false 1 [])
              (.tip false 1 [(34,116),(57,81)])
              (.tip false 1 [(34,116),(57,81)])
              (.tip false 1 []))
            (.tip false 1 [])
            (.cut 116 ⟨0,848427,521638,0⟩
              (.tip false 1 [])
              (.tip false 1 [(34,116),(57,81)])
              (.tip false 1 [(34,116),(57,81)])
              (.tip false 1 []))))
        (.tip false 1 []))
      (.tip false 1 [(20,102),(71,81)])
      (.tip false 1 [])
      (.tip false 1 []))
    (.tip false 1 [])
    (.cut 108 ⟨0,850238,519730,0⟩
      (.tip false 1 [])
      (.cut 116 ⟨0,848682,521383,0⟩
        (.tip false 1 [])
        (.cut 86 ⟨0,847241,522862,0⟩
          (.tip false 1 [])
          (.tip false 1 [(20,86),(71,81)])
          (.tip false 1 [(20,116),(71,81)])
          (.tip false 1 []))
        (.cut 81 ⟨660160,844294,0,0⟩
          (.cut 108 ⟨0,849789,520179,0⟩
            (.tip false 1 [])
            (.cut 108 ⟨0,849462,520506,0⟩
              (.tip false 1 [])
              (.tip false 1 [(34,116),(57,81)])
              (.tip false 1 [(34,108),(57,81)])
              (.tip false 1 []))
            (.cut 174 ⟨651717,850000,0,711000⟩
              (.tip false 1 [(34,108)])
              (.tip false 1 [(34,108),(57,81)])
              (.tip false 1 [])
              (.tip false 1 [(34,108),(57,81)]))
            (.tip false 1 []))
          (.tip false 1 [(71,81)])
          (.tip false 1 [])
          (.tip false 1 []))
        (.tip false 1 []))
      (.cut 171 ⟨648711,852000,0,710000⟩
        (.tip false 1 [(34,91),(57,161)])
        (.cut 174 ⟨651717,850000,0,711000⟩
          (.tip false 1 [(34,91),(57,173)])
          (.cut 81 ⟨660160,844294,0,0⟩
            (.tip false 1 [(71,81)])
            (.tip false 1 [(71,81)])
            (.tip false 1 [])
            (.tip false 1 []))
          (.tip false 1 [])
          (.cut 81 ⟨660160,844294,0,0⟩
            (.cut 173 ⟨649635,851000,0,710500⟩
              (.tip false 1 [(34,91)])
              (.tip false 1 [(20,108),(71,81)])
              (.tip false 1 [])
              (.cut 91 ⟨0,851395,518110,0⟩
                (.tip false 1 [])
                (.tip false 1 [(34,91),(57,81)])
                (.tip false 1 [(34,91),(57,81)])
                (.tip false 1 [])))
            (.tip false 1 [(71,81)])
            (.tip false 1 [])
            (.tip false 1 [])))
        (.tip false 1 [])
        (.cut 91 ⟨0,852871,516634,0⟩
          (.tip false 1 [])
          (.cut 81 ⟨660160,844294,0,0⟩
            (.cut 91 ⟨0,852029,517476,0⟩
              (.tip false 1 [])
              (.tip false 1 [(34,91),(57,81)])
              (.tip false 1 [(34,91),(57,81)])
              (.tip false 1 []))
            (.tip false 1 [(71,81)])
            (.tip false 1 [])
            (.tip false 1 []))
          (.cut 81 ⟨660160,844294,0,0⟩
            (.cut 167 ⟨648150,854000,0,709000⟩
              (.tip false 1 [(34,104),(57,164)])
              (.cut 168 ⟨648259,853000,0,709500⟩
                (.tip false 1 [(34,114),(57,164)])
                (.tip false 1 [(20,91),(71,81)])
                (.tip false 1 [])
                (.cut 114 ⟨0,853712,515862,0⟩
                  (.tip false 1 [])
                  (.cut 114 ⟨0,853527,516047,0⟩
                    (.tip false 1 [])
                    (.tip false 1 [(20,91),(71,81)])
                    (.tip false 1 [(34,114),(57,81)])
                    (.tip false 1 []))
                  (.cut 164 ⟨642725,853900,0,709450⟩
                    (.tip false 1 [(34,114)])
                    (.tip false 1 [(34,114),(57,81)])
                    (.tip false 1 [])
                    (.tip false 1 [(34,114),(57,81)]))
                  (.tip false 1 [])))
              (.tip false 1 [])
              (.cut 104 ⟨0,854450,514372,0⟩
                (.tip false 1 [])
                (.cut 114 ⟨0,854040,515534,0⟩
                  (.tip false 1 [])
                  (.tip false 1 [(34,114),(57,81)])
                  (.tip false 1 [(34,114),(57,81)])
                  (.tip false 1 []))
                (.cut 169 ⟨648364,855000,0,708500⟩
                  (.tip false 1 [(34,104)])
                  (.tip false 1 [(34,104),(57,81)])
                  (.tip false 1 [])
                  (.tip false 1 [(34,104),(57,81)]))
                (.tip false 1 [])))
            (.tip false 1 [(71,81)])
            (.tip false 1 [])
            (.tip false 1 []))
          (.tip false 1 [])))
      (.tip false 1 [])))

private theorem block17Checked :
    decision ⟨663264,855245,525547,715499⟩ block17 = true := by
  decide +kernel

private def block18 : ProofTree :=
  (.cut 27 ⟨633805,870368,0,0⟩
    (.cut 121 ⟨0,871348,491261,0⟩
      (.tip false 1 [])
      (.cut 118 ⟨0,867766,502295,0⟩
        (.tip false 1 [])
        (.tip false 1 [(34,33)])
        (.tip false 1 [(34,118),(57,27)])
        (.tip false 1 []))
      (.tip false 1 [(34,123),(57,27)])
      (.tip false 1 []))
    (.cut 161 ⟨638117,852000,0,711000⟩
      (.cut 118 ⟨0,867766,502295,0⟩
        (.tip false 1 [])
        (.cut 88 ⟨0,864581,505402,0⟩
          (.tip false 1 [])
          (.tip false 1 [(34,113)])
          (.tip false 1 [(34,88)])
          (.tip false 1 []))
        (.tip false 1 [(34,118),(57,160)])
        (.tip false 1 []))
      (.cut 165 ⟨643731,849000,0,712000⟩
        (.tip false 1 [(71,162)])
        (.cut 81 ⟨660160,844294,0,0⟩
          (.tip false 1 [(71,149)])
          (.tip false 1 [(71,81)])
          (.tip false 1 [])
          (.tip false 1 []))
        (.tip false 1 [])
        (.tip false 1 [(71,81)]))
      (.tip false 1 [])
      (.cut 84 ⟨647374,864279,0,0⟩
        (.cut 118 ⟨0,867766,502295,0⟩
          (.tip false 1 [])
          (.cut 88 ⟨0,864581,505402,0⟩
            (.tip false 1 [])
            (.cut 88 ⟨0,863348,506635,0⟩
              (.tip false 1 [])
              (.tip false 1 [(34,113),(57,164)])
              (.tip false 1 [(34,88),(57,84)])
              (.tip false 1 []))
            (.tip false 1 [(20,88),(71,84)])
            (.tip false 1 []))
          (.cut 160 ⟨623832,868500,0,707000⟩
            (.tip false 1 [(34,118)])
            (.tip false 1 [(20,118),(71,84)])
            (.tip false 1 [])
            (.tip false 1 [(20,118),(71,84)]))
          (.tip false 1 []))
        (.cut 80 ⟨655348,859172,0,0⟩
          (.cut 170 ⟨648602,855500,0,708250⟩
            (.cut 164 ⟨642725,853900,0,709450⟩
              (.tip false 1 [(34,113)])
              (.tip false 1 [(71,168)])
              (.tip false 1 [])
              (.tip false 1 [(34,113),(57,167)]))
            (.tip false 1 [(20,104),(71,164)])
            (.tip false 1 [])
            (.cut 88 ⟨0,863348,506635,0⟩
              (.tip false 1 [])
              (.cut 113 ⟨0,862458,511481,0⟩
                (.tip false 1 [])
                (.tip false 1 [(20,113),(71,80)])
                (.cut 172 ⟨648946,856000,0,708000⟩
                  (.tip false 1 [(34,88)])
                  (.tip false 1 [])
                  (.tip false 1 [])
                  (.tip false 1 [(20,88),(71,80)]))
                (.tip false 1 []))
              (.tip false 1 [(20,88),(71,80)])
              (.tip false 1 [])))
          (.cut 81 ⟨660160,844294,0,0⟩
            (.cut 167 ⟨648150,854000,0,709000⟩
              (.tip false 1 [(34,95),(57,164)])
              (.cut 168 ⟨648259,853000,0,709500⟩
                (.tip false 1 [(71,164)])
                (.tip false 1 [(71,171)])
                (.tip false 1 [])
                (.tip false 1 [(71,164)]))
              (.tip false 1 [])
              (.cut 172 ⟨648946,856000,0,708000⟩
                (.tip false 1 [(34,95),(57,169)])
                (.cut 169 ⟨648364,855000,0,708500⟩
                  (.tip false 1 [(34,95)])
                  (.tip false 1 [(71,81)])
                  (.tip false 1 [])
                  (.cut 170 ⟨648602,855500,0,708250⟩
                    (.tip false 1 [(34,95)])
                    (.tip false 1 [(20,104),(71,81)])
                    (.tip false 1 [])
                    (.tip false 1 [(34,95),(57,82)])))
                (.tip false 1 [])
                (.cut 78 ⟨657926,857429,0,0⟩
                  (.tip false 1 [(20,95),(71,78)])
                  (.cut 78 ⟨658905,856450,0,0⟩
                    (.tip false 1 [(20,95),(71,78)])
                    (.tip false 1 [(20,95),(71,82)])
                    (.tip false 1 [])
                    (.tip false 1 []))
                  (.tip false 1 [])
                  (.tip false 1 []))))
            (.tip false 1 [(71,81)])
            (.tip false 1 [])
            (.tip false 1 []))
          (.tip false 1 [])
          (.tip false 1 []))
        (.tip false 1 [])
        (.tip false 1 [])))
    (.tip false 1 [])
    (.tip false 1 []))

private theorem block18Checked :
    decision ⟨663264,878296,513575,715499⟩ block18 = true := by
  decide +kernel

private def block19 : ProofTree :=
  (.cut 104 ⟨0,855246,513576,0⟩ (.tip false 1 []) block17 block18 (.tip false 1 []))

private theorem block19Checked :
    decision ⟨663264,878296,525547,715499⟩ block19 = true :=
  joinChecked (by decide +kernel)
    (Or.inl rfl)
    (Or.inr block17Checked)
    (Or.inr block18Checked)
    (Or.inl rfl)

private def block20 : ProofTree :=
  (.cut 158 ⟨615111,855000,0,715500⟩ block12 block16 (.tip false 1 []) block19)

private theorem block20Checked :
    decision ⟨663264,878296,525547,727499⟩ block20 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block12Checked)
    (Or.inr block16Checked)
    (Or.inl rfl)
    (Or.inr block19Checked)

private def block21 : ProofTree :=
  (.cut 102 ⟨0,843706,525548,0⟩ (.tip false 1 []) block11 block20 (.tip false 1 []))

private theorem block21Checked :
    decision ⟨663264,878296,538380,727499⟩ block21 = true :=
  joinChecked (by decide +kernel)
    (Or.inl rfl)
    (Or.inr block11Checked)
    (Or.inr block20Checked)
    (Or.inl rfl)

private def block22 : ProofTree :=
  (.cut 156 ⟨600936,847500,0,727500⟩ block9 block10 (.tip false 1 []) block21)

private theorem block22Checked :
    decision ⟨663264,878296,538380,739737⟩ block22 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block9Checked)
    (Or.inr block10Checked)
    (Or.inl rfl)
    (Or.inr block21Checked)

private def block23 : ProofTree :=
  (.cut 149 ⟨652816,519976,0,716950⟩
    (.cut 142 ⟨640269,508360,0,727500⟩
      (.cut 139 ⟨632140,501551,0,732784⟩
        (.tip false 1 [(34,120),(57,139)])
        (.tip false 1 [(71,139)])
        (.tip false 1 [])
        (.tip false 1 [(34,120),(57,150)]))
      (.tip false 1 [(71,139)])
      (.tip false 1 [])
      (.tip false 1 [(20,120),(71,141)]))
    (.tip false 1 [(71,149)])
    (.tip false 1 [])
    (.cut 149 ⟨656137,519976,0,713629⟩
      (.tip false 1 [(20,120),(71,149)])
      (.tip false 1 [(71,149)])
      (.tip false 1 [])
      (.cut 79 ⟨665317,834277,0,0⟩
        (.tip false 1 [(34,120),(57,79)])
        (.tip false 1 [(20,120),(71,10)])
        (.tip false 1 [])
        (.tip false 1 []))))

private theorem block23Checked :
    decision ⟨672705,836328,538380,739737⟩ block23 = true := by
  decide +kernel

private def block24 : ProofTree :=
  (.cut 79 ⟨663265,836329,0,0⟩ block22 block23 (.tip false 1 []) (.tip false 1 []))

private theorem block24Checked :
    decision ⟨672705,878296,538380,739737⟩ block24 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block22Checked)
    (Or.inr block23Checked)
    (Or.inl rfl)
    (Or.inl rfl)

private def block25 : ProofTree :=
  (.cut 145 ⟨619392,490857,0,739738⟩ block7 block8 (.tip false 1 []) block24)

private theorem block25Checked :
    decision ⟨672705,878296,538380,764916⟩ block25 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block7Checked)
    (Or.inr block8Checked)
    (Or.inl rfl)
    (Or.inr block24Checked)

private def block26 : ProofTree :=
  (.cut 32 ⟨0,828470,538381,0⟩ (.tip false 1 []) block6 block25 (.tip false 1 []))

private theorem block26Checked :
    decision ⟨672705,878296,626715,764916⟩ block26 = true :=
  joinChecked (by decide +kernel)
    (Or.inl rfl)
    (Or.inr block6Checked)
    (Or.inr block25Checked)
    (Or.inl rfl)

private def block27 : ProofTree :=
  (.cut 138 ⟨586588,464860,0,764917⟩ block4 block5 (.tip false 1 []) block26)

private theorem block27Checked :
    decision ⟨672705,878296,626715,813247⟩ block27 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block4Checked)
    (Or.inr block5Checked)
    (Or.inl rfl)
    (Or.inr block26Checked)

private def block28 : ProofTree :=
  (.cut 125 ⟨0,897564,448240,0⟩
    (.tip false 1 [])
    (.cut 148 ⟨527521,420230,0,802874⟩
      (.cut 124 ⟨0,891702,455919,0⟩
        (.tip false 1 [])
        (.cut 111 ⟨0,886472,464418,0⟩
          (.tip false 1 [])
          (.tip true 1 [(52,98),(69,148)])
          (.tip true 1 [(15,111),(106,148)])
          (.tip false 1 []))
        (.tip true 1 [(52,125),(69,148)])
        (.tip false 1 []))
      (.tip false 1 [(71,148)])
      (.tip false 1 [])
      (.cut 124 ⟨0,891702,455919,0⟩
        (.tip false 1 [])
        (.cut 111 ⟨0,886472,464418,0⟩
          (.tip false 1 [])
          (.tip true 1 [(15,98),(106,148)])
          (.tip true 1 [(15,111),(106,148)])
          (.tip false 1 []))
        (.tip true 1 [(15,125),(106,148)])
        (.tip false 1 [])))
    (.cut 93 ⟨0,909850,424368,0⟩
      (.tip false 1 [])
      (.cut 148 ⟨527518,420230,0,802872⟩
        (.cut 117 ⟨0,904377,435504,0⟩
          (.tip false 1 [])
          (.cut 126 ⟨0,901808,442263,0⟩
            (.tip false 1 [])
            (.cut 126 ⟨0,900886,443185,0⟩
              (.tip false 1 [])
              (.tip true 1 [(15,55),(106,148)])
              (.tip true 1 [(15,126),(106,148)])
              (.tip false 1 []))
            (.cut 117 ⟨0,903387,436494,0⟩
              (.tip false 1 [])
              (.tip true 1 [(15,126),(106,148)])
              (.tip true 1 [(15,117),(106,148)])
              (.tip false 1 []))
            (.tip false 1 []))
          (.cut 110 ⟨0,907819,428298,0⟩
            (.tip false 1 [])
            (.cut 105 ⟨0,906553,432557,0⟩
              (.tip false 1 [])
              (.tip true 1 [(15,117),(106,148)])
              (.tip true 1 [(52,105),(69,148)])
              (.tip false 1 []))
            (.tip true 1 [(52,110),(69,148)])
            (.tip false 1 []))
          (.tip false 1 []))
        (.tip false 1 [(71,148)])
        (.tip false 1 [])
        (.cut 117 ⟨0,904377,435504,0⟩
          (.tip false 1 [])
          (.cut 126 ⟨0,901808,442263,0⟩
            (.tip false 1 [])
            (.tip true 1 [(15,55),(106,148)])
            (.tip true 1 [(15,117),(106,148)])
            (.tip false 1 []))
          (.cut 110 ⟨0,907819,428298,0⟩
            (.tip false 1 [])
            (.tip true 1 [(15,105),(106,148)])
            (.tip true 1 [(15,110),(106,148)])
            (.tip false 1 []))
          (.tip false 1 [])))
      (.cut 148 ⟨527519,420230,0,802872⟩
        (.cut 96 ⟨0,914481,416871,0⟩
          (.tip false 1 [])
          (.cut 96 ⟨0,913005,418347,0⟩
            (.tip false 1 [])
            (.cut 127 ⟨0,911951,0,812045⟩
              (.tip false 1 [])
              (.tip true 1 [(52,93),(69,148)])
              (.tip false 1 [])
              (.tip true 1 [(52,93),(69,148)]))
            (.tip true 1 [(106,128),(15,96)])
            (.tip false 1 []))
          (.cut 112 ⟨0,916226,413436,0⟩
            (.tip false 1 [])
            (.cut 128 ⟨0,914706,0,811512⟩
              (.tip false 1 [])
              (.tip true 1 [(106,128),(15,96)])
              (.tip false 1 [])
              (.tip true 1 [(15,112),(106,148)]))
            (.cut 128 ⟨0,915019,0,811199⟩
              (.tip false 1 [])
              (.tip true 1 [(106,128)])
              (.tip false 1 [])
              (.tip true 1 [(15,112),(106,148)]))
            (.tip false 1 []))
          (.tip false 1 []))
        (.tip false 1 [(71,148)])
        (.tip false 1 [])
        (.cut 96 ⟨0,914481,416871,0⟩
          (.tip false 1 [])
          (.cut 96 ⟨0,913005,418347,0⟩
            (.tip false 1 [])
            (.tip true 1 [(15,93),(106,148)])
            (.tip true 1 [(15,96),(106,148)])
            (.tip false 1 []))
          (.cut 112 ⟨0,916226,413436,0⟩
            (.tip false 1 [])
            (.tip true 1 [(15,112),(106,148)])
            (.tip true 1 [(15,112),(106,148)])
            (.tip false 1 []))
          (.tip false 1 [])))
      (.tip false 1 []))
    (.tip false 1 []))

private theorem block28Checked :
    decision ⟨537426,917701,476135,813247⟩ block28 = true := by
  decide +kernel

private def block29 : ProofTree :=
  (.cut 133 ⟨0,933229,0,794281⟩
    (.tip false 1 [])
    (.cut 148 ⟨527521,420230,0,802875⟩
      (.cut 106 ⟨0,924382,388563,0⟩
        (.tip false 1 [])
        (.cut 128 ⟨0,915019,0,811199⟩
          (.tip false 1 [])
          (.tip true 1 [(106,128)])
          (.tip false 1 [])
          (.cut 52 ⟨0,922641,400587,0⟩
            (.tip false 1 [])
            (.cut 52 ⟨0,921423,401805,0⟩
              (.tip false 1 [])
              (.tip true 1 [(15,52),(106,148)])
              (.tip true 1 [(52,52),(69,148)])
              (.tip false 1 []))
            (.cut 106 ⟨0,923249,389696,0⟩
              (.tip false 1 [])
              (.tip true 1 [(15,52),(106,148)])
              (.tip true 1 [(52,106),(69,148)])
              (.tip false 1 []))
            (.tip false 1 [])))
        (.cut 133 ⟨0,927931,0,799579⟩
          (.tip false 1 [])
          (.cut 128 ⟨0,915019,0,811199⟩
            (.tip false 1 [])
            (.tip true 1 [(106,128)])
            (.tip false 1 [])
            (.tip true 1 [(15,106),(106,148)]))
          (.tip false 1 [])
          (.tip true 1 [(106,133),(15,100)]))
        (.tip false 1 []))
      (.tip false 1 [(71,148)])
      (.tip false 1 [])
      (.cut 106 ⟨0,924382,388563,0⟩
        (.tip false 1 [])
        (.cut 52 ⟨0,922641,400587,0⟩
          (.tip false 1 [])
          (.cut 52 ⟨0,921423,401805,0⟩
            (.tip false 1 [])
            (.tip true 1 [(15,52),(106,148)])
            (.tip true 1 [(15,52),(106,148)])
            (.tip false 1 []))
          (.cut 106 ⟨0,923249,389696,0⟩
            (.tip false 1 [])
            (.cut 148 ⟨530271,420230,0,800118⟩
              (.tip true 1 [(15,52),(106,148)])
              (.tip false 1 [(71,148)])
              (.tip false 1 [])
              (.tip true 1 [(52,52),(69,148)]))
            (.tip true 1 [(15,106),(106,148)])
            (.tip false 1 []))
          (.tip false 1 []))
        (.cut 148 ⟨530271,420230,0,800118⟩
          (.tip true 1 [(106,133),(15,100)])
          (.tip false 1 [(71,148)])
          (.tip false 1 [])
          (.tip true 1 [(106,133),(15,100)]))
        (.tip false 1 [])))
    (.tip false 1 [])
    (.cut 92 ⟨0,937429,376999,0⟩
      (.tip false 1 [])
      (.cut 106 ⟨0,924382,388563,0⟩
        (.tip false 1 [])
        (.tip true 1 [(52,52)])
        (.cut 89 ⟨0,934953,381716,0⟩
          (.tip false 1 [])
          (.cut 100 ⟨0,933428,385014,0⟩
            (.tip false 1 [])
            (.tip true 1 [(69,133),(52,100)])
            (.tip true 1 [(69,133),(52,100)])
            (.tip false 1 []))
          (.cut 92 ⟨0,936587,377841,0⟩
            (.tip false 1 [])
            (.tip true 1 [(69,133),(52,89)])
            (.tip true 1 [(69,133),(52,92)])
            (.tip false 1 []))
          (.tip false 1 []))
        (.tip false 1 []))
      (.cut 99 ⟨0,951865,362451,0⟩
        (.tip false 1 [])
        (.cut 97 ⟨0,944264,368499,0⟩
          (.tip false 1 [])
          (.cut 107 ⟨0,939125,373595,0⟩
            (.tip false 1 [])
            (.cut 107 ⟨0,938878,373842,0⟩
              (.tip false 1 [])
              (.cut 87 ⟨0,938426,375948,0⟩
                (.tip false 1 [])
                (.tip true 1 [(69,133),(52,87)])
                (.tip true 1 [(69,133),(52,87)])
                (.tip false 1 []))
              (.tip true 1 [(69,133),(52,107)])
              (.tip false 1 []))
            (.tip true 1 [(106,130),(15,97)])
            (.tip false 1 []))
          (.cut 99 ⟨0,950915,363401,0⟩
            (.tip false 1 [])
            (.tip true 1 [(106,131),(15,97)])
            (.tip true 1 [(106,131),(15,99)])
            (.tip false 1 []))
          (.tip false 1 []))
        (.cut 94 ⟨0,955421,356176,0⟩
          (.tip false 1 [])
          (.cut 99 ⟨0,953329,360987,0⟩
            (.tip false 1 [])
            (.tip true 1 [(106,131),(15,99)])
            (.tip true 1 [(106,132),(15,94)])
            (.tip false 1 []))
          (.cut 94 ⟨0,956542,355055,0⟩
            (.tip false 1 [])
            (.tip true 1 [(106,132),(15,94)])
            (.tip true 1 [(106,132),(15,94)])
            (.tip false 1 []))
          (.tip false 1 []))
        (.tip false 1 []))
      (.tip false 1 [])))

private theorem block29Checked :
    decision ⟨537426,958116,404639,813247⟩ block29 = true := by
  decide +kernel

private def block30 : ProofTree :=
  (.cut 115 ⟨0,917702,404640,0⟩ (.tip false 1 []) block28 block29 (.tip false 1 []))

private theorem block30Checked :
    decision ⟨537426,958116,476135,813247⟩ block30 = true :=
  joinChecked (by decide +kernel)
    (Or.inl rfl)
    (Or.inr block28Checked)
    (Or.inr block29Checked)
    (Or.inl rfl)

private def block31 : ProofTree :=
  (.tip true 1 [(106,148)])

private theorem block31Checked :
    decision ⟨569604,836145,476135,813247⟩ block31 = true := by
  decide +kernel

private def block32 : ProofTree :=
  (.cut 106 ⟨0,923249,389696,0⟩
    (.tip false 1 [])
    (.cut 117 ⟨0,904630,435251,0⟩
      (.tip false 1 [])
      (.cut 125 ⟨0,894979,450825,0⟩
        (.tip false 1 [])
        (.tip true 1 [(52,98)])
        (.tip true 1 [(52,55)])
        (.tip false 1 []))
      (.cut 96 ⟨0,914621,416731,0⟩
        (.tip false 1 [])
        (.tip true 1 [(52,93)])
        (.tip true 1 [(52,52)])
        (.tip false 1 []))
      (.tip false 1 []))
    (.cut 97 ⟨0,944264,368499,0⟩
      (.tip false 1 [])
      (.tip true 1 [(10,100),(111,8)])
      (.cut 94 ⟨0,954828,356769,0⟩
        (.tip false 1 [])
        (.tip true 1 [(10,99),(111,8)])
        (.tip true 1 [(10,94),(111,8)])
        (.tip false 1 []))
      (.tip false 1 []))
    (.tip false 1 []))

private theorem block32Checked :
    decision ⟨569604,958116,476135,754373⟩ block32 = true := by
  decide +kernel

private def block33 : ProofTree :=
  (.cut 45 ⟨537427,836146,0,754374⟩ block30 block31 (.tip false 1 []) block32)

private theorem block33Checked :
    decision ⟨569604,958116,476135,813247⟩ block33 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block30Checked)
    (Or.inr block31Checked)
    (Or.inl rfl)
    (Or.inr block32Checked)

private def block34 : ProofTree :=
  (.cut 107 ⟨0,939125,373595,0⟩
    (.tip false 1 [])
    (.cut 96 ⟨0,913904,417448,0⟩
      (.tip false 1 [])
      (.tip true 1 [(52,55)])
      (.tip true 1 [(10,52),(111,8)])
      (.tip false 1 []))
    (.cut 94 ⟨0,956542,355055,0⟩
      (.tip false 1 [])
      (.tip true 1 [(10,99),(111,8)])
      (.tip true 1 [(106,53),(15,8)])
      (.tip false 1 []))
    (.tip false 1 []))

private theorem block34Checked :
    decision ⟨569604,999999,476135,727641⟩ block34 = true := by
  decide +kernel

private def block35 : ProofTree :=
  (.cut 60 ⟨0,958117,0,727642⟩ (.tip false 1 []) block33 (.tip false 1 []) block34)

private theorem block35Checked :
    decision ⟨569604,999999,476135,813247⟩ block35 = true :=
  joinChecked (by decide +kernel)
    (Or.inl rfl)
    (Or.inr block33Checked)
    (Or.inl rfl)
    (Or.inr block34Checked)

private def block36 : ProofTree :=
  (.cut 93 ⟨0,910154,424065,0⟩
    (.tip false 1 [])
    (.cut 124 ⟨0,892576,455045,0⟩
      (.tip false 1 [])
      (.cut 148 ⟨527520,420230,0,802874⟩
        (.cut 111 ⟨0,886472,464418,0⟩
          (.tip false 1 [])
          (.tip true 1 [(52,98),(69,148)])
          (.tip true 1 [(15,124),(106,148)])
          (.tip false 1 []))
        (.tip false 1 [(71,148)])
        (.tip false 1 [])
        (.cut 111 ⟨0,886472,464418,0⟩
          (.tip false 1 [])
          (.tip true 1 [(15,98),(106,148)])
          (.tip true 1 [(15,124),(106,148)])
          (.tip false 1 [])))
      (.cut 148 ⟨527520,420230,0,802874⟩
        (.cut 117 ⟨0,903387,436494,0⟩
          (.tip false 1 [])
          (.cut 125 ⟨0,897564,448240,0⟩
            (.tip false 1 [])
            (.tip true 1 [(52,125),(69,148)])
            (.cut 126 ⟨0,901116,442955,0⟩
              (.tip false 1 [])
              (.tip true 1 [(15,55),(106,148)])
              (.tip true 1 [(15,126),(106,148)])
              (.tip false 1 []))
            (.tip false 1 []))
          (.cut 110 ⟨0,907819,428298,0⟩
            (.tip false 1 [])
            (.cut 105 ⟨0,906495,432615,0⟩
              (.tip false 1 [])
              (.cut 117 ⟨0,904630,435251,0⟩
                (.tip false 1 [])
                (.tip true 1 [(52,117),(69,148)])
                (.tip true 1 [(15,105),(106,148)])
                (.tip false 1 []))
              (.tip true 1 [(52,105),(69,148)])
              (.tip false 1 []))
            (.tip true 1 [(52,110),(69,148)])
            (.tip false 1 []))
          (.tip false 1 []))
        (.tip false 1 [(71,148)])
        (.tip false 1 [])
        (.cut 117 ⟨0,903387,436494,0⟩
          (.tip false 1 [])
          (.cut 125 ⟨0,897564,448240,0⟩
            (.tip false 1 [])
            (.tip true 1 [(15,125),(106,148)])
            (.cut 126 ⟨0,901116,442955,0⟩
              (.tip false 1 [])
              (.tip true 1 [(15,55),(106,148)])
              (.tip true 1 [(15,126),(106,148)])
              (.tip false 1 []))
            (.tip false 1 []))
          (.cut 110 ⟨0,907819,428298,0⟩
            (.tip false 1 [])
            (.tip true 1 [(15,105),(106,148)])
            (.tip true 1 [(15,110),(106,148)])
            (.tip false 1 []))
          (.tip false 1 [])))
      (.tip false 1 []))
    (.cut 106 ⟨0,923249,389696,0⟩
      (.tip false 1 [])
      (.cut 148 ⟨527519,420230,0,802872⟩
        (.cut 115 ⟨0,917178,405164,0⟩
          (.tip false 1 [])
          (.cut 96 ⟨0,914205,417147,0⟩
            (.tip false 1 [])
            (.cut 127 ⟨0,912221,0,811775⟩
              (.tip false 1 [])
              (.cut 127 ⟨0,911533,0,812463⟩
                (.tip false 1 [])
                (.tip true 1 [(52,93),(69,148)])
                (.tip false 1 [])
                (.tip true 1 [(52,93),(69,148)]))
              (.tip false 1 [])
              (.cut 96 ⟨0,913005,418347,0⟩
                (.tip false 1 [])
                (.tip true 1 [(52,93),(69,148)])
                (.tip true 1 [(52,96),(69,148)])
                (.tip false 1 [])))
            (.cut 112 ⟨0,915777,413885,0⟩
              (.tip false 1 [])
              (.cut 128 ⟨0,914466,0,811752⟩
                (.tip false 1 [])
                (.tip true 1 [(106,128),(15,96)])
                (.tip false 1 [])
                (.tip true 1 [(15,96),(106,148)]))
              (.cut 128 ⟨0,915019,0,811199⟩
                (.tip false 1 [])
                (.tip true 1 [(106,128)])
                (.tip false 1 [])
                (.tip true 1 [(52,112),(69,148)]))
              (.tip false 1 []))
            (.tip false 1 []))
          (.cut 128 ⟨0,915019,0,811199⟩
            (.tip false 1 [])
            (.tip true 1 [(106,128)])
            (.tip false 1 [])
            (.cut 52 ⟨0,921691,401537,0⟩
              (.tip false 1 [])
              (.cut 52 ⟨0,920631,402597,0⟩
                (.tip false 1 [])
                (.tip true 1 [(15,115),(106,148)])
                (.tip true 1 [(52,52),(69,148)])
                (.tip false 1 []))
              (.tip true 1 [(52,52),(69,148)])
              (.tip false 1 [])))
          (.tip false 1 []))
        (.tip false 1 [(71,148)])
        (.tip false 1 [])
        (.cut 115 ⟨0,917178,405164,0⟩
          (.tip false 1 [])
          (.cut 96 ⟨0,914205,417147,0⟩
            (.tip false 1 [])
            (.cut 96 ⟨0,913005,418347,0⟩
              (.tip false 1 [])
              (.tip true 1 [(15,93),(106,148)])
              (.tip true 1 [(15,96),(106,148)])
              (.tip false 1 []))
            (.cut 112 ⟨0,915777,413885,0⟩
              (.tip false 1 [])
              (.tip true 1 [(15,96),(106,148)])
              (.tip true 1 [(15,112),(106,148)])
              (.tip false 1 []))
            (.tip false 1 []))
          (.cut 52 ⟨0,921691,401537,0⟩
            (.tip false 1 [])
            (.cut 52 ⟨0,920631,402597,0⟩
              (.tip false 1 [])
              (.tip true 1 [(15,115),(106,148)])
              (.tip true 1 [(15,52),(106,148)])
              (.tip false 1 []))
            (.cut 148 ⟨530271,420230,0,800120⟩
              (.tip true 1 [(15,52),(106,148)])
              (.tip false 1 [(71,148)])
              (.tip false 1 [])
              (.tip true 1 [(52,52),(69,148)]))
            (.tip false 1 []))
          (.tip false 1 [])))
      (.cut 148 ⟨527517,420230,0,802871⟩
        (.cut 133 ⟨0,927931,0,799579⟩
          (.tip false 1 [])
          (.cut 128 ⟨0,915019,0,811199⟩
            (.tip false 1 [])
            (.tip true 1 [(106,128)])
            (.tip false 1 [])
            (.tip true 1 [(52,106),(69,148)]))
          (.tip false 1 [])
          (.tip true 1 [(106,133),(15,100)]))
        (.tip false 1 [(71,148)])
        (.tip false 1 [])
        (.cut 148 ⟨530271,420230,0,800117⟩
          (.tip true 1 [(106,133),(15,100)])
          (.tip false 1 [(71,148)])
          (.tip false 1 [])
          (.cut 106 ⟨0,924382,388563,0⟩
            (.tip false 1 [])
            (.tip true 1 [(52,106),(69,148)])
            (.tip true 1 [(106,133),(15,100)])
            (.tip false 1 []))))
      (.tip false 1 []))
    (.tip false 1 []))

private theorem block36Checked :
    decision ⟨537426,932530,476135,813247⟩ block36 = true := by
  decide +kernel

private def block37 : ProofTree :=
  (.cut 137 ⟨602346,477348,0,756033⟩
    (.cut 151 ⟨573596,454968,0,780519⟩
      (.tip true 1 [(106,148)])
      (.tip false 1 [(71,148)])
      (.tip false 1 [])
      (.tip false 1 [(71,138)]))
    (.tip false 1 [(71,41)])
    (.tip false 1 [])
    (.cut 142 ⟨640268,508360,0,727500⟩
      (.tip false 1 [(71,146)])
      (.tip false 1 [(71,146)])
      (.tip false 1 [])
      (.tip false 1 [(71,149)])))

private theorem block37Checked :
    decision ⟨672705,836145,476135,813247⟩ block37 = true := by
  decide +kernel

private def block38 : ProofTree :=
  (.cut 27 ⟨633557,870616,0,0⟩
    (.cut 155 ⟨592570,866500,0,722000⟩
      (.cut 93 ⟨0,910154,424065,0⟩
        (.tip false 1 [])
        (.cut 153 ⟨577311,867000,0,735000⟩
          (.cut 125 ⟨0,897564,448240,0⟩
            (.tip false 1 [])
            (.cut 124 ⟨0,891702,455919,0⟩
              (.tip false 1 [])
              (.tip true 1 [(52,98)])
              (.tip true 1 [(52,125)])
              (.tip false 1 []))
            (.cut 117 ⟨0,904590,435291,0⟩
              (.tip false 1 [])
              (.tip true 1 [(52,55)])
              (.tip true 1 [(52,110)])
              (.tip false 1 []))
            (.tip false 1 []))
          (.tip false 1 [(71,154)])
          (.tip false 1 [])
          (.cut 125 ⟨0,897564,448240,0⟩
            (.tip false 1 [])
            (.tip false 1 [(34,125)])
            (.tip true 1 [(52,55)])
            (.tip false 1 [])))
        (.cut 153 ⟨577311,867000,0,735000⟩
          (.cut 106 ⟨0,923249,389696,0⟩
            (.tip false 1 [])
            (.cut 115 ⟨0,917178,405164,0⟩
              (.tip false 1 [])
              (.tip true 1 [(52,93)])
              (.tip true 1 [(52,52)])
              (.tip false 1 []))
            (.cut 100 ⟨0,931394,387048,0⟩
              (.tip false 1 [])
              (.tip true 1 [(52,106)])
              (.tip true 1 [(52,100),(69,8)])
              (.tip false 1 []))
            (.tip false 1 []))
          (.tip true 1 [(106,154)])
          (.tip false 1 [])
          (.cut 106 ⟨0,923249,389696,0⟩
            (.tip false 1 [])
            (.cut 115 ⟨0,917178,405164,0⟩
              (.tip false 1 [])
              (.tip true 1 [(52,93)])
              (.tip true 1 [(52,52)])
              (.tip false 1 []))
            (.tip true 1 [(52,100),(69,8)])
            (.tip false 1 [])))
        (.tip false 1 []))
      (.cut 156 ⟨600936,847500,0,727500⟩
        (.tip false 1 [(71,154)])
        (.tip false 1 [(71,146)])
        (.tip false 1 [])
        (.tip false 1 [(71,158)]))
      (.tip false 1 [])
      (.cut 115 ⟨0,917178,405164,0⟩
        (.tip false 1 [])
        (.cut 125 ⟨0,897564,448240,0⟩
          (.tip false 1 [])
          (.cut 160 ⟨623832,868500,0,707000⟩
            (.cut 124 ⟨0,891702,455919,0⟩
              (.tip false 1 [])
              (.cut 158 ⟨615111,855000,0,715500⟩
                (.tip false 1 [(34,98)])
                (.tip false 1 [])
                (.tip false 1 [])
                (.tip false 1 [(34,98)]))
              (.cut 158 ⟨615111,855000,0,715500⟩
                (.tip false 1 [(34,125)])
                (.tip false 1 [])
                (.tip false 1 [])
                (.tip false 1 [(34,125)]))
              (.tip false 1 []))
            (.tip false 1 [(71,158)])
            (.tip false 1 [])
            (.cut 124 ⟨0,891702,455919,0⟩
              (.tip false 1 [])
              (.tip false 1 [(20,98),(71,54)])
              (.tip false 1 [(34,125),(57,54)])
              (.tip false 1 [])))
          (.cut 54 ⟨629008,888453,0,0⟩
            (.cut 157 ⟨608108,908000,0,708000⟩
              (.cut 110 ⟨0,909208,426909,0⟩
                (.tip false 1 [])
                (.tip false 1 [(34,55)])
                (.tip false 1 [(34,93)])
                (.tip false 1 []))
              (.cut 158 ⟨615111,855000,0,715500⟩
                (.cut 117 ⟨0,903551,436330,0⟩
                  (.tip false 1 [])
                  (.tip false 1 [(34,55)])
                  (.cut 105 ⟨0,906580,432530,0⟩
                    (.tip false 1 [])
                    (.tip false 1 [(34,117)])
                    (.tip false 1 [(34,105)])
                    (.tip false 1 []))
                  (.tip false 1 []))
                (.tip false 1 [])
                (.tip false 1 [])
                (.cut 160 ⟨623832,868500,0,707000⟩
                  (.cut 117 ⟨0,903551,436330,0⟩
                    (.tip false 1 [])
                    (.cut 126 ⟨0,901451,442620,0⟩
                      (.tip false 1 [])
                      (.tip false 1 [(34,55)])
                      (.tip false 1 [(34,126)])
                      (.tip false 1 []))
                    (.cut 105 ⟨0,906580,432530,0⟩
                      (.tip false 1 [])
                      (.tip false 1 [(34,117)])
                      (.tip false 1 [(34,105)])
                      (.tip false 1 []))
                    (.tip false 1 []))
                  (.tip false 1 [])
                  (.tip false 1 [])
                  (.cut 117 ⟨0,903551,436330,0⟩
                    (.tip false 1 [])
                    (.tip false 1 [(34,55),(57,54)])
                    (.tip false 1 [(34,105),(57,54)])
                    (.tip false 1 []))))
              (.tip false 1 [])
              (.cut 105 ⟨0,908066,431044,0⟩
                (.tip false 1 [])
                (.cut 117 ⟨0,903599,436282,0⟩
                  (.tip false 1 [])
                  (.tip false 1 [(34,55),(57,160)])
                  (.tip false 1 [(34,105),(57,160)])
                  (.tip false 1 []))
                (.cut 96 ⟨0,913005,418347,0⟩
                  (.tip false 1 [])
                  (.tip false 1 [(20,93),(71,83)])
                  (.tip false 1 [(20,96),(71,83)])
                  (.tip false 1 []))
                (.tip false 1 [])))
            (.tip false 1 [(71,54)])
            (.tip false 1 [])
            (.tip false 1 []))
          (.tip false 1 []))
        (.cut 157 ⟨608108,908000,0,708000⟩
          (.cut 106 ⟨0,924382,388563,0⟩
            (.tip false 1 [])
            (.tip true 1 [(52,52)])
            (.tip true 1 [(52,100),(69,8)])
            (.tip false 1 []))
          (.cut 54 ⟨629008,888453,0,0⟩
            (.tip false 1 [(71,158)])
            (.tip false 1 [(71,54)])
            (.tip false 1 [])
            (.tip false 1 []))
          (.tip false 1 [])
          (.cut 106 ⟨0,924382,388563,0⟩
            (.tip false 1 [])
            (.cut 83 ⟨623336,915382,0,0⟩
              (.tip false 1 [(34,52),(57,159)])
              (.tip false 1 [(71,83)])
              (.tip false 1 [])
              (.tip false 1 []))
            (.cut 83 ⟨623336,915382,0,0⟩
              (.cut 159 ⟨619315,924000,0,704000⟩
                (.tip false 1 [(34,100),(57,8)])
                (.tip false 1 [(71,83)])
                (.tip false 1 [])
                (.tip false 1 [(34,100),(57,8)]))
              (.tip false 1 [(71,83)])
              (.tip false 1 [])
              (.tip false 1 []))
            (.tip false 1 [])))
        (.tip false 1 [])))
    (.cut 139 ⟨632887,501551,0,732037⟩
      (.cut 156 ⟨600936,847500,0,727500⟩
        (.tip false 1 [(71,153)])
        (.tip false 1 [(71,146)])
        (.tip false 1 [])
        (.tip false 1 [(71,155)]))
      (.tip false 1 [(71,146)])
      (.tip false 1 [])
      (.cut 163 ⟨642625,847500,0,713000⟩
        (.cut 158 ⟨615111,855000,0,715500⟩
          (.tip false 1 [(71,155)])
          (.tip false 1 [(71,150)])
          (.tip false 1 [])
          (.tip false 1 [(71,27)]))
        (.cut 79 ⟨663265,836329,0,0⟩
          (.tip false 1 [(71,149)])
          (.tip false 1 [(71,149)])
          (.tip false 1 [])
          (.tip false 1 []))
        (.tip false 1 [])
        (.cut 82 ⟨658269,857704,0,0⟩
          (.tip false 1 [(71,21)])
          (.tip false 1 [(71,10)])
          (.tip false 1 [])
          (.tip false 1 []))))
    (.tip false 1 [])
    (.tip false 1 []))

private theorem block38Checked :
    decision ⟨672705,932530,476135,754373⟩ block38 = true := by
  decide +kernel

private def block39 : ProofTree :=
  (.cut 45 ⟨537427,836146,0,754374⟩ block36 block37 (.tip false 1 []) block38)

private theorem block39Checked :
    decision ⟨672705,932530,476135,813247⟩ block39 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block36Checked)
    (Or.inr block37Checked)
    (Or.inl rfl)
    (Or.inr block38Checked)

private def block40 : ProofTree :=
  (.cut 8 ⟨569605,932531,0,0⟩ block35 block39 (.tip false 1 []) (.tip false 1 []))

private theorem block40Checked :
    decision ⟨672705,999999,476135,813247⟩ block40 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block35Checked)
    (Or.inr block39Checked)
    (Or.inl rfl)
    (Or.inl rfl)

private def block41 : ProofTree :=
  (.cut 123 ⟨0,878297,476136,0⟩ (.tip false 1 []) block27 block40 (.tip false 1 []))

private theorem block41Checked :
    decision ⟨672705,999999,626715,813247⟩ block41 = true :=
  joinChecked (by decide +kernel)
    (Or.inl rfl)
    (Or.inr block27Checked)
    (Or.inr block40Checked)
    (Or.inl rfl)

private def block42 : ProofTree :=
  (.cut 147 ⟨494366,391963,0,813248⟩ block2 block3 (.tip false 1 []) block41)

private theorem block42Checked :
    decision ⟨672705,999999,626715,999999⟩ block42 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block2Checked)
    (Or.inr block3Checked)
    (Or.inl rfl)
    (Or.inr block41Checked)

private def block43 : ProofTree :=
  (.cut 15 ⟨0,749392,626716,0⟩ (.tip false 1 []) block1 block42 (.tip false 1 []))

private theorem block43Checked :
    decision ⟨672705,999999,999999,999999⟩ block43 = true :=
  joinChecked (by decide +kernel)
    (Or.inl rfl)
    (Or.inr block1Checked)
    (Or.inr block42Checked)
    (Or.inl rfl)

private def block44 : ProofTree :=
  (.cut 29 ⟨725720,0,0,702011⟩
    (.cut 34 ⟨0,0,617177,764490⟩
      (.tip false 1 [])
      (.tip false 1 [])
      (.cut 148 ⟨526514,420230,0,803876⟩
        (.tip true 1 [(106,5)])
        (.tip false 1 [(12,35),(71,5)])
        (.tip false 1 [])
        (.cut 150 ⟨639992,507469,0,730542⟩
          (.tip false 1 [(12,34),(71,46)])
          (.tip false 1 [(12,34),(71,41)])
          (.tip false 1 [])
          (.tip false 1 [(71,149)])))
      (.cut 65 ⟨0,0,827536,645734⟩
        (.tip false 1 [])
        (.tip false 1 [])
        (.cut 149 ⟨656137,519976,0,713629⟩
          (.cut 18 ⟨0,0,722032,723608⟩
            (.tip false 1 [])
            (.tip false 1 [])
            (.tip false 1 [(34,34),(49,149)])
            (.tip false 1 [(34,64),(49,149)]))
          (.tip false 1 [(34,34),(49,149)])
          (.tip false 1 [])
          (.cut 16 ⟨0,678375,752803,0⟩
            (.tip false 1 [])
            (.tip false 1 [(34,64),(49,149)])
            (.tip false 1 [(14,67),(20,14),(71,22)])
            (.tip false 1 [])))
        (.cut 69 ⟨0,653852,779919,0⟩
          (.tip false 1 [])
          (.tip false 1 [(34,39)])
          (.tip false 1 [(34,69),(57,22)])
          (.tip false 1 []))))
    (.tip false 1 [])
    (.tip false 1 [])
    (.cut 36 ⟨792612,0,716122,0⟩
      (.cut 68 ⟨0,598881,852240,0⟩
        (.tip false 1 [])
        (.tip false 1 [(34,39),(71,29)])
        (.cut 69 ⟨0,662514,771257,0⟩
          (.tip false 1 [])
          (.cut 29 ⟨750184,0,0,677547⟩
            (.tip false 1 [(12,65),(22,69),(71,29)])
            (.tip false 1 [])
            (.tip false 1 [])
            (.tip false 3 [(38,65),(62,69),(2,37),(211,50)]))
          (.cut 29 ⟨750184,0,0,677547⟩
            (.tip false 1 [(34,16),(71,29)])
            (.tip false 1 [])
            (.tip false 1 [])
            (.cut 14 ⟨0,701050,722469,0⟩
              (.tip false 1 [])
              (.tip false 1 [(20,16),(71,50)])
              (.tip false 1 [(20,14),(71,50)])
              (.tip false 1 [])))
          (.tip false 1 []))
        (.tip false 1 []))
      (.tip false 1 [])
      (.cut 24 ⟨885455,593491,0,0⟩
        (.cut 48 ⟨792249,628006,0,622281⟩
          (.cut 29 ⟨750184,0,0,677547⟩
            (.tip false 1 [(71,29)])
            (.tip false 1 [])
            (.tip false 1 [])
            (.tip false 1 [(71,50)]))
          (.tip false 1 [(71,50)])
          (.tip false 1 [])
          (.cut 23 ⟨841165,677004,0,0⟩
            (.tip false 1 [(71,49)])
            (.tip false 1 [(71,49)])
            (.tip false 1 [])
            (.tip false 1 [])))
        (.cut 44 ⟨905026,371232,0,616446⟩
          (.tip false 1 [(71,43)])
          (.tip false 1 [(71,43)])
          (.tip false 1 [])
          (.tip false 1 [(34,11),(37,44)]))
        (.tip false 1 [])
        (.tip false 1 []))
      (.tip false 1 [])))

private theorem block44Checked :
    decision ⟨999999,711559,999999,999999⟩ block44 = true := by
  decide +kernel

private def block45 : ProofTree :=
  (.cut 7 ⟨672706,711560,0,0⟩ block43 block44 (.tip false 1 []) (.tip false 1 []))

private theorem block45Checked :
    decision ⟨999999,999999,999999,999999⟩ block45 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block43Checked)
    (Or.inr block44Checked)
    (Or.inl rfl)
    (Or.inl rfl)

theorem upper {x : Quad} (hx : x.LE ⟨999999,999999,999999,999999⟩)
    (hc : ProductTree.Valid CommonPeaks.combined x)
    (ho : ProductTree.Valid ordinary x)
    (hf : 3375740000000 ≤ price x.a x.b x.d) :
    Quad.dot ⟨71,91,34,83⟩ x < 200999669 ∨
    Quad.dot ⟨111,121,52,106⟩ x < 276999524 := by
  have ht : ProductTree.Valid table x := by
    unfold ProductTree.Valid table
    rw [List.forall_mem_append, List.forall_mem_append]
    exact ⟨hc,ho,four_valid hf⟩
  exact TwoProductTree.sound ht hx block45Checked

end Erdos699.Peaks.Eight.Six2061
