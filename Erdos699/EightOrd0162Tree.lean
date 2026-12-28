module

public import Erdos699.EightOrd0162Table

/-!
# A box certificate for order 0162

At each of the 559 splits, the indicated row rules out a lower corner.
Each leaf contradicts one of the two interpolation inequalities.
All comparisons are checked in the kernel on natural numbers.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162
open Nine Nine.Combine ProductTree

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 7500000

private def lower : List (Quad × ℕ) := [
  (⟨227,202,72,170⟩, 486998000),
  (⟨199,141,55,128⟩, 379999293)]

private def decision := ProductTree.inspectAny table lower

private theorem joinChecked {U : Quad} {i : ℕ} {v : Quad} {a b c d : Branch}
    (h : decide ((ProductTree.fetch table i).C ≤ (ProductTree.fetch table i).value v) = true)
    (ha : v.a = 0 ∨ decision ⟨v.a-1,U.b,U.c,U.d⟩ a = true)
    (hb : v.b = 0 ∨ decision ⟨U.a,v.b-1,U.c,U.d⟩ b = true)
    (hc : v.c = 0 ∨ decision ⟨U.a,U.b,v.c-1,U.d⟩ c = true)
    (hd : v.d = 0 ∨ decision ⟨U.a,U.b,U.c,v.d-1⟩ d = true) :
    decision U (.cut i v a b c d) = true := by
  simp only [decision, ProductTree.inspectAny, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  exact ⟨h,ha,hb,hc,hd⟩

private def block1 : Branch :=
  (.cut 99 ⟨0,0,620969,756921⟩
    (.tip 1 [])
    (.tip 1 [])
    (.cut 158 ⟨0,0,461445,887344⟩
      (.tip 1 [])
      (.tip 1 [])
      (.cut 6 ⟨616511,0,0,905246⟩
        (.tip 1 [(128,164)])
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(13,83),(128,59)]))
      (.cut 66 ⟨0,0,564231,842164⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 156 ⟨0,0,539550,861506⟩
          (.tip 1 [])
          (.tip 1 [])
          (.cut 70 ⟨667556,740500,0,0⟩
            (.tip 1 [(13,71),(128,59)])
            (.cut 68 ⟨669767,735000,0,0⟩
              (.tip 1 [(13,69),(128,60)])
              (.tip 1 [(13,102),(128,61)])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 []))
          (.cut 70 ⟨667556,740500,0,0⟩
            (.tip 1 [(55,117),(68,71),(73,44)])
            (.tip 1 [(55,117),(141,102)])
            (.tip 1 [])
            (.tip 1 [])))
        (.cut 115 ⟨0,0,578999,820948⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(55,45),(141,83)])
          (.tip 1 [(55,50),(141,83)]))))
    (.cut 101 ⟨0,660825,772946,0⟩
      (.tip 1 [])
      (.tip 1 [(55,92)])
      (.tip 1 [(55,100),(141,83)])
      (.tip 1 [])))

private theorem block1Checked :
    decision ⟨673416,749391,999999,999999⟩ block1 = true := by
  decide +kernel

private def block2 : Branch :=
  (.cut 166 ⟨555290,0,0,943492⟩
    (.cut 167 ⟨0,874169,0,901392⟩
      (.tip 1 [])
      (.tip 1 [(128,173)])
      (.tip 1 [])
      (.tip 1 [(128,10)]))
    (.tip 1 [])
    (.tip 1 [])
    (.cut 174 ⟨583576,820500,0,785000⟩
      (.tip 1 [(128,10)])
      (.cut 161 ⟨630422,0,0,883081⟩
        (.tip 1 [(128,53)])
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(13,83),(128,53)]))
      (.tip 1 [])
      (.cut 89 ⟨633805,870368,0,0⟩
        (.tip 1 [(13,3),(128,134)])
        (.tip 1 [(141,163)])
        (.tip 1 [])
        (.tip 1 []))))

private theorem block2Checked :
    decision ⟨673416,911496,370247,999999⟩ block2 = true := by
  decide +kernel

private def block3 : Branch :=
  (.cut 6 ⟨617467,0,0,904290⟩
    (.cut 177 ⟨551548,828500,0,785000⟩
      (.cut 167 ⟨0,874169,0,901392⟩
        (.tip 1 [])
        (.tip 1 [(128,151)])
        (.tip 1 [])
        (.tip 1 [(13,168),(128,10)]))
      (.cut 170 ⟨0,0,410978,930752⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(128,53)])
        (.tip 1 [(128,53)]))
      (.tip 1 [])
      (.tip 1 [(13,168),(128,134)]))
    (.tip 1 [])
    (.tip 1 [])
    (.cut 174 ⟨583576,820500,0,785000⟩
      (.tip 1 [(13,168),(128,10)])
      (.cut 392 ⟨656000,796406,0,0⟩
        (.cut 161 ⟨630422,0,0,883081⟩
          (.tip 1 [(128,53)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(13,390),(128,53)]))
        (.cut 161 ⟨630422,0,0,883081⟩
          (.tip 1 [(128,53)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(13,83),(128,53)]))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])
      (.cut 89 ⟨633805,870368,0,0⟩
        (.tip 1 [(13,168),(128,134)])
        (.cut 390 ⟨654000,807514,0,0⟩
          (.tip 1 [(141,186)])
          (.tip 1 [(141,83)])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))))

private theorem block3Checked :
    decision ⟨673416,911496,461530,952424⟩ block3 = true := by
  decide +kernel

private def block4 : Branch :=
  (.cut 179 ⟨0,862362,508458,0⟩
    (.tip 1 [])
    (.tip 1 [(21,104),(34,155),(107,160)])
    (.tip 1 [(13,97),(128,10)])
    (.tip 1 []))

private theorem block4Checked :
    decision ⟨569716,911496,626715,887256⟩ block4 = true := by
  decide +kernel

private def block5 : Branch :=
  (.cut 156 ⟨0,0,539550,861506⟩
    (.tip 1 [])
    (.tip 1 [])
    (.tip 1 [(128,54)])
    (.tip 1 [(13,124),(128,57)]))

private theorem block5Checked :
    decision ⟨621401,822249,582699,887256⟩ block5 = true := by
  decide +kernel

private def block6 : Branch :=
  (.cut 156 ⟨0,0,539550,861506⟩
    (.tip 1 [])
    (.tip 1 [])
    (.cut 56 ⟨598801,758590,0,851732⟩
      (.tip 1 [(128,54)])
      (.tip 1 [(128,59)])
      (.tip 1 [])
      (.tip 1 [(13,398),(128,57)]))
    (.cut 118 ⟨0,0,573982,830483⟩
      (.tip 1 [])
      (.tip 1 [])
      (.cut 149 ⟨615163,779397,0,835378⟩
        (.tip 1 [(128,57)])
        (.cut 66 ⟨0,0,564231,842164⟩
          (.tip 1 [])
          (.tip 1 [])
          (.cut 58 ⟨605563,766664,0,845422⟩
            (.tip 1 [(128,55)])
            (.cut 108 ⟨0,0,550528,855618⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(128,55)])
              (.tip 1 [(128,55)]))
            (.tip 1 [])
            (.tip 1 [(13,398),(128,62)]))
          (.cut 404 ⟨658903,775818,0,0⟩
            (.cut 65 ⟨0,0,569368,840182⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(13,403),(128,142)])
              (.tip 1 [(55,64),(68,403),(73,142)]))
            (.tip 1 [(55,64),(68,398),(73,62)])
            (.tip 1 [])
            (.tip 1 [])))
        (.tip 1 [])
        (.cut 403 ⟨658808,778954,0,0⟩
          (.cut 150 ⟨617759,783301,0,831625⟩
            (.tip 1 [(55,63),(73,148)])
            (.tip 1 [(55,63),(73,148)])
            (.tip 1 [])
            (.tip 1 [(13,397),(128,143)]))
          (.tip 1 [(55,63),(141,398)])
          (.tip 1 [])
          (.tip 1 [])))
      (.cut 403 ⟨658808,778954,0,0⟩
        (.cut 115 ⟨0,0,578999,820948⟩
          (.tip 1 [])
          (.tip 1 [])
          (.cut 135 ⟨620755,787097,0,827774⟩
            (.tip 1 [(55,118),(73,143)])
            (.cut 118 ⟨0,0,575490,828975⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(55,118),(73,144)])
              (.tip 1 [(55,112),(73,135)]))
            (.tip 1 [])
            (.tip 1 [(13,397),(128,135)]))
          (.tip 1 [(55,116),(141,397)]))
        (.tip 1 [(55,118),(141,398)])
        (.tip 1 [])
        (.tip 1 []))))

private theorem block6Checked :
    decision ⟨660999,787795,582699,887256⟩ block6 = true := by
  decide +kernel

private def block7 : Branch :=
  (.cut 136 ⟨630371,799293,0,814166⟩
    (.tip 1 [(55,124),(86,139)])
    (.cut 394 ⟨658000,789539,0,0⟩
      (.cut 147 ⟨626630,793307,0,820428⟩
        (.tip 1 [(128,139)])
        (.cut 130 ⟨624234,790760,0,824216⟩
          (.tip 1 [(55,116),(73,146)])
          (.cut 115 ⟨0,0,578999,820948⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(128,146)])
            (.tip 1 [(55,116)]))
          (.tip 1 [])
          (.cut 115 ⟨0,0,578999,820948⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(13,393),(128,139)])
            (.tip 1 [(55,116),(68,393),(73,147)])))
        (.tip 1 [])
        (.cut 145 ⟨628098,796019,0,816685⟩
          (.tip 1 [(55,116),(73,147)])
          (.cut 393 ⟨657000,792712,0,0⟩
            (.tip 1 [(55,116),(73,147)])
            (.tip 1 [(55,116)])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])
          (.cut 392 ⟨656000,796406,0,0⟩
            (.tip 1 [(128,136)])
            (.tip 1 [(13,393),(128,145)])
            (.tip 1 [])
            (.tip 1 []))))
      (.cut 403 ⟨658808,778954,0,0⟩
        (.cut 115 ⟨0,0,578999,820948⟩
          (.tip 1 [])
          (.tip 1 [])
          (.cut 396 ⟨658531,788006,0,0⟩
            (.tip 1 [(13,395),(128,146)])
            (.tip 1 [(13,397),(128,141)])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [(55,116),(141,395)]))
        (.tip 1 [(55,116),(141,398)])
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 [])
    (.cut 391 ⟨655000,800967,0,0⟩
      (.cut 153 ⟨0,812571,566825,0⟩
        (.tip 1 [])
        (.cut 172 ⟨635737,806097,0,807081⟩
          (.tip 1 [(13,93),(128,172)])
          (.tip 1 [(128,172)])
          (.tip 1 [])
          (.tip 1 [(55,93),(86,137)]))
        (.cut 137 ⟨638084,809073,0,803740⟩
          (.tip 1 [(13,154),(128,138)])
          (.tip 1 [(13,390),(128,172)])
          (.tip 1 [])
          (.tip 1 [(13,154),(128,132)]))
        (.tip 1 []))
      (.cut 393 ⟨657000,792712,0,0⟩
        (.tip 1 [(13,392),(128,133)])
        (.tip 1 [(55,119),(141,394)])
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 [])))

private theorem block7Checked :
    decision ⟨660999,822249,582699,827021⟩ block7 = true := by
  decide +kernel

private def block8 : Branch :=
  (.cut 141 ⟨621402,787796,0,827022⟩ block5 block6 (.tip 1 []) block7)

private theorem block8Checked :
    decision ⟨660999,822249,582699,887256⟩ block8 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block5Checked)
    (Or.inr block6Checked)
    (Or.inl rfl)
    (Or.inr block7Checked)

private def block9 : Branch :=
  (.cut 157 ⟨0,0,539652,861314⟩
    (.tip 1 [])
    (.tip 1 [])
    (.cut 131 ⟨597888,746862,0,868864⟩
      (.tip 1 [(128,140)])
      (.cut 187 ⟨668000,739152,0,0⟩
        (.tip 1 [(13,70),(128,59)])
        (.tip 1 [(13,102),(128,60)])
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])
      (.cut 72 ⟨666156,747500,0,0⟩
        (.tip 1 [(13,73),(128,140)])
        (.tip 1 [(55,156),(141,83)])
        (.tip 1 [])
        (.tip 1 [])))
    (.cut 12 ⟨666255,746600,0,0⟩
      (.cut 67 ⟨0,0,564085,842447⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 402 ⟨663000,756881,0,0⟩
          (.cut 108 ⟨0,0,550618,855528⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(13,401),(128,55)])
            (.tip 1 [(13,401),(128,55)]))
          (.cut 108 ⟨0,0,550618,855528⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(55,114),(68,72),(73,131)])
            (.tip 1 [(55,98),(141,72)]))
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [(55,45),(141,72)]))
      (.cut 98 ⟨0,0,557808,850618⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(55,117),(141,19)])
        (.tip 1 [(55,107),(141,19)]))
      (.tip 1 [])
      (.tip 1 [])))

private theorem block9Checked :
    decision ⟨673416,762933,582699,887256⟩ block9 = true := by
  decide +kernel

private def block10 : Branch :=
  (.cut 400 ⟨661000,762934,0,0⟩ block8 block9 (.tip 1 []) (.tip 1 []))

private theorem block10Checked :
    decision ⟨673416,822249,582699,887256⟩ block10 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block8Checked)
    (Or.inr block9Checked)
    (Or.inl rfl)
    (Or.inl rfl)

private def block11 : Branch :=
  (.cut 398 ⟨659000,774378,0,0⟩
    (.cut 95 ⟨0,801914,584834,0⟩
      (.tip 1 [])
      (.cut 111 ⟨0,0,595315,790240⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 392 ⟨656000,796406,0,0⟩
          (.tip 1 [(55,159),(68,391),(73,133)])
          (.tip 1 [(55,159),(141,393)])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [(55,155),(86,391)]))
      (.cut 390 ⟨654000,807514,0,0⟩
        (.cut 153 ⟨0,812571,566825,0⟩
          (.tip 1 [])
          (.cut 121 ⟨0,808468,581062,0⟩
            (.tip 1 [])
            (.tip 1 [(13,121),(128,172)])
            (.tip 1 [(13,93),(128,138)])
            (.tip 1 []))
          (.cut 90 ⟨0,820119,560871,0⟩
            (.tip 1 [])
            (.tip 1 [(13,154),(128,138)])
            (.tip 1 [(13,90),(128,138)])
            (.tip 1 []))
          (.tip 1 []))
        (.cut 391 ⟨655000,800967,0,0⟩
          (.tip 1 [(13,121),(128,172)])
          (.cut 392 ⟨656000,796406,0,0⟩
            (.tip 1 [(55,119),(73,133)])
            (.tip 1 [(55,119),(141,393)])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 []))
    (.cut 401 ⟨662000,759645,0,0⟩
      (.tip 1 [(55,85),(141,399)])
      (.tip 1 [(55,85),(141,83)])
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 [])
    (.tip 1 []))

private theorem block11Checked :
    decision ⟨673416,822249,626715,812646⟩ block11 = true := by
  decide +kernel

private def block12 : Branch :=
  (.cut 119 ⟨0,0,582700,812647⟩ (.tip 1 []) (.tip 1 []) block10 block11)

private theorem block12Checked :
    decision ⟨673416,822249,626715,887256⟩ block12 = true :=
  joinChecked (by decide +kernel)
    (Or.inl rfl)
    (Or.inl rfl)
    (Or.inr block10Checked)
    (Or.inr block11Checked)

private def block13 : Branch :=
  (.cut 126 ⟨0,838104,531272,0⟩
    (.tip 1 [])
    (.cut 391 ⟨655000,800967,0,0⟩
      (.cut 153 ⟨0,812571,566825,0⟩
        (.tip 1 [])
        (.tip 1 [(55,155),(86,390)])
        (.tip 1 [(55,171),(86,132)])
        (.tip 1 []))
      (.cut 403 ⟨658808,778954,0,0⟩
        (.tip 1 [(55,155),(86,392)])
        (.tip 1 [(55,85),(141,83)])
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 []))
    (.cut 89 ⟨633805,870368,0,0⟩
      (.cut 120 ⟨0,878297,476134,0⟩
        (.tip 1 [])
        (.tip 1 [(55,94),(86,89)])
        (.tip 1 [(13,168),(128,134)])
        (.tip 1 []))
      (.cut 390 ⟨654000,807514,0,0⟩
        (.cut 184 ⟨0,855906,513323,0⟩
          (.tip 1 [])
          (.cut 125 ⟨0,851307,518198,0⟩
            (.tip 1 [])
            (.tip 1 [(55,105),(86,132)])
            (.tip 1 [(55,125),(86,132)])
            (.tip 1 []))
          (.cut 8 ⟨647374,864279,0,0⟩
            (.tip 1 [(55,179),(86,8)])
            (.cut 179 ⟨0,862362,508458,0⟩
              (.tip 1 [])
              (.cut 180 ⟨0,860041,509781,0⟩
                (.tip 1 [])
                (.cut 179 ⟨0,859469,511351,0⟩
                  (.tip 1 [])
                  (.tip 1 [(55,181),(86,132)])
                  (.tip 1 [(55,179),(86,132)])
                  (.tip 1 []))
                (.tip 1 [(141,186)])
                (.tip 1 []))
              (.cut 186 ⟨652441,862079,0,0⟩
                (.cut 186 ⟨651773,862747,0,0⟩
                  (.tip 1 [(55,123),(86,8)])
                  (.tip 1 [(141,186)])
                  (.tip 1 [])
                  (.tip 1 []))
                (.tip 1 [(141,186)])
                (.tip 1 [])
                (.tip 1 []))
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 [(141,83)])
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 []))

private theorem block13Checked :
    decision ⟨673416,911496,626715,784999⟩ block13 = true := by
  decide +kernel

private def block14 : Branch :=
  (.cut 176 ⟨569717,822250,0,785000⟩ block4 block12 (.tip 1 []) block13)

private theorem block14Checked :
    decision ⟨673416,911496,626715,887256⟩ block14 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block4Checked)
    (Or.inr block12Checked)
    (Or.inl rfl)
    (Or.inr block13Checked)

private def block15 : Branch :=
  (.cut 158 ⟨0,0,461531,887257⟩ (.tip 1 []) (.tip 1 []) block3 block14)

private theorem block15Checked :
    decision ⟨673416,911496,626715,952424⟩ block15 = true :=
  joinChecked (by decide +kernel)
    (Or.inl rfl)
    (Or.inl rfl)
    (Or.inr block3Checked)
    (Or.inr block14Checked)

private def block16 : Branch :=
  (.cut 169 ⟨0,0,370248,952425⟩ (.tip 1 []) (.tip 1 []) block2 block15)

private theorem block16Checked :
    decision ⟨673416,911496,626715,999999⟩ block16 = true :=
  joinChecked (by decide +kernel)
    (Or.inl rfl)
    (Or.inl rfl)
    (Or.inr block2Checked)
    (Or.inr block15Checked)

private def block17 : Branch :=
  (.cut 185 ⟨0,914621,416732,0⟩
    (.tip 1 [])
    (.tip 1 [(86,129),(55,155)])
    (.tip 1 [(128,122),(13,1)])
    (.tip 1 []))

private theorem block17Checked :
    decision ⟨569604,999999,626715,812498⟩ block17 = true := by
  decide +kernel

private def block18 : Branch :=
  (.cut 120 ⟨0,876521,477910,0⟩
    (.tip 1 [])
    (.cut 391 ⟨655000,800967,0,0⟩
      (.cut 91 ⟨0,828470,538381,0⟩
        (.tip 1 [])
        (.cut 95 ⟨0,801914,584834,0⟩
          (.tip 1 [])
          (.cut 111 ⟨0,0,595315,790240⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(55,159),(73,133)])
            (.tip 1 [(55,155)]))
          (.cut 137 ⟨638084,809073,0,803740⟩
            (.tip 1 [(21,119),(34,124),(107,172)])
            (.cut 390 ⟨654000,807514,0,0⟩
              (.tip 1 [(13,121),(128,172)])
              (.tip 1 [(13,121),(128,172)])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 [])
            (.cut 153 ⟨0,812571,566825,0⟩
              (.tip 1 [])
              (.tip 1 [(55,93),(86,137)])
              (.tip 1 [(13,171),(128,132)])
              (.tip 1 [])))
          (.tip 1 []))
        (.cut 176 ⟨569717,822250,0,785000⟩
          (.tip 1 [(55,105),(86,177)])
          (.tip 1 [(13,390),(128,138)])
          (.tip 1 [])
          (.cut 127 ⟨0,855246,513576,0⟩
            (.tip 1 [])
            (.cut 128 ⟨0,849331,520637,0⟩
              (.tip 1 [])
              (.tip 1 [(55,105),(86,132)])
              (.tip 1 [(55,125),(86,132)])
              (.tip 1 []))
            (.cut 8 ⟨646761,864892,0,0⟩
              (.cut 89 ⟨633805,870368,0,0⟩
                (.tip 1 [(55,179),(86,89)])
                (.tip 1 [(55,179),(86,8)])
                (.tip 1 [])
                (.tip 1 []))
              (.cut 179 ⟨0,862362,508458,0⟩
                (.tip 1 [])
                (.cut 390 ⟨654000,807514,0,0⟩
                  (.cut 180 ⟨0,860041,509781,0⟩
                    (.tip 1 [])
                    (.cut 179 ⟨0,859469,511351,0⟩
                      (.tip 1 [])
                      (.tip 1 [(55,181),(86,132)])
                      (.tip 1 [(55,179),(86,132)])
                      (.tip 1 []))
                    (.tip 1 [(141,186)])
                    (.tip 1 []))
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 []))
                (.cut 186 ⟨652772,861748,0,0⟩
                  (.cut 186 ⟨651773,862747,0,0⟩
                    (.tip 1 [(55,123),(86,8)])
                    (.tip 1 [(141,186)])
                    (.tip 1 [])
                    (.tip 1 []))
                  (.tip 1 [(141,186)])
                  (.tip 1 [])
                  (.tip 1 []))
                (.tip 1 []))
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 [])))
        (.tip 1 []))
      (.cut 398 ⟨659000,774378,0,0⟩
        (.cut 111 ⟨0,0,595315,790240⟩
          (.tip 1 [])
          (.tip 1 [])
          (.cut 392 ⟨656000,796406,0,0⟩
            (.tip 1 [(55,159),(73,133)])
            (.tip 1 [(55,159),(141,393)])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [(55,155),(86,392)]))
        (.cut 401 ⟨662000,759645,0,0⟩
          (.tip 1 [(55,85),(141,399)])
          (.tip 1 [(55,85),(141,83)])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 []))
    (.cut 89 ⟨633557,870616,0,0⟩
      (.cut 178 ⟨536773,838000,0,785000⟩
        (.tip 1 [(86,182),(55,2)])
        (.tip 1 [(128,133)])
        (.tip 1 [])
        (.cut 183 ⟨0,911142,423076,0⟩
          (.tip 1 [])
          (.tip 1 [(13,168),(128,134)])
          (.tip 1 [(13,2),(128,134)])
          (.tip 1 [])))
      (.cut 390 ⟨654000,807514,0,0⟩
        (.cut 175 ⟨579691,820750,0,785000⟩
          (.tip 1 [(128,176)])
          (.tip 1 [(128,138)])
          (.tip 1 [])
          (.tip 1 [(141,186)]))
        (.tip 1 [(141,83)])
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 []))

private theorem block18Checked :
    decision ⟨673416,932530,626715,812498⟩ block18 = true := by
  decide +kernel

private def block19 : Branch :=
  (.cut 0 ⟨569605,932531,0,0⟩ block17 block18 (.tip 1 []) (.tip 1 []))

private theorem block19Checked :
    decision ⟨673416,999999,626715,812498⟩ block19 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block17Checked)
    (Or.inr block18Checked)
    (Or.inl rfl)
    (Or.inl rfl)

private def block20 : Branch :=
  (.cut 9 ⟨0,911497,0,812499⟩ (.tip 1 []) block16 (.tip 1 []) block19)

private theorem block20Checked :
    decision ⟨673416,999999,626715,999999⟩ block20 = true :=
  joinChecked (by decide +kernel)
    (Or.inl rfl)
    (Or.inr block16Checked)
    (Or.inl rfl)
    (Or.inr block19Checked)

private def block21 : Branch :=
  (.cut 87 ⟨0,749392,626716,0⟩ (.tip 1 []) block1 block20 (.tip 1 []))

private theorem block21Checked :
    decision ⟨673416,999999,999999,999999⟩ block21 = true :=
  joinChecked (by decide +kernel)
    (Or.inl rfl)
    (Or.inr block1Checked)
    (Or.inr block20Checked)
    (Or.inl rfl)

private def block22 : Branch :=
  (.cut 99 ⟨0,0,620969,756921⟩
    (.tip 1 [])
    (.tip 1 [])
    (.cut 51 ⟨629378,0,0,883275⟩
      (.cut 113 ⟨0,0,441831,916553⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(128,164)])
        (.tip 1 [(55,104),(73,6)]))
      (.tip 1 [])
      (.tip 1 [])
      (.cut 191 ⟨713000,0,0,809615⟩
        (.cut 118 ⟨0,0,573982,830483⟩
          (.tip 1 [])
          (.tip 1 [])
          (.cut 193 ⟨695000,0,0,849920⟩
            (.cut 190 ⟨684000,0,0,865366⟩
              (.cut 156 ⟨0,0,539550,861506⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(55,165),(58,161),(141,102)])
                (.tip 1 [(55,107),(141,102)]))
              (.tip 1 [])
              (.tip 1 [])
              (.cut 108 ⟨0,0,550759,855387⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(55,114),(58,74),(141,102)])
                (.tip 1 [(55,107),(58,82),(141,102)])))
            (.tip 1 [])
            (.tip 1 [])
            (.cut 195 ⟨704000,0,0,836064⟩
              (.cut 194 ⟨699000,0,0,842129⟩
                (.tip 1 [(55,107),(58,81),(141,102)])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(55,64),(58,80),(141,102)]))
              (.tip 1 [])
              (.tip 1 [])
              (.cut 78 ⟨709891,0,0,831250⟩
                (.tip 1 [(55,64),(58,79),(141,83)])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(55,118),(58,76),(141,83)]))))
          (.cut 119 ⟨0,0,582699,812647⟩
            (.tip 1 [])
            (.tip 1 [])
            (.cut 77 ⟨710368,0,0,825500⟩
              (.tip 1 [(55,118),(141,83)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(55,116),(58,76),(141,83)]))
            (.tip 1 [(55,159),(58,14),(141,83)])))
        (.tip 1 [])
        (.tip 1 [])
        (.cut 192 ⟨720000,0,0,789426⟩
          (.cut 111 ⟨0,0,595315,790240⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(55,159),(58,75),(141,83)])
            (.tip 1 [(55,111),(141,83)]))
          (.tip 1 [])
          (.tip 1 [])
          (.cut 84 ⟨725720,0,0,702011⟩
            (.tip 1 [(55,85),(58,84),(141,83)])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(170,84),(57,83)])))))
    (.cut 7 ⟨0,0,813456,648069⟩
      (.tip 1 [])
      (.tip 1 [])
      (.cut 106 ⟨0,0,734909,705130⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 88 ⟨0,0,698230,734441⟩
          (.tip 1 [])
          (.tip 1 [])
          (.cut 84 ⟨725720,0,0,702011⟩
            (.tip 1 [(55,85),(58,84),(141,83)])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(170,84),(57,83)]))
          (.tip 1 [(72,110),(170,84),(57,83)]))
        (.tip 1 [(72,96),(170,84),(57,83)]))
      (.cut 16 ⟨0,646568,779383,0⟩
        (.tip 1 [])
        (.tip 1 [(72,92)])
        (.tip 1 [(72,96),(130,83)])
        (.tip 1 []))))

private theorem block22Checked :
    decision ⟨735474,710848,999999,999999⟩ block22 = true := by
  decide +kernel

private def block23 : Branch :=
  (.cut 16 ⟨0,646568,779383,0⟩
    (.tip 1 [])
    (.tip 1 [(72,92),(170,84)])
    (.tip 1 [(72,96),(170,84),(57,83)])
    (.tip 1 []))

private theorem block23Checked :
    decision ⟨747612,710848,999999,683870⟩ block23 = true := by
  decide +kernel

private def block24 : Branch :=
  (.cut 4 ⟨782833,697700,0,0⟩
    (.cut 189 ⟨777553,700890,0,0⟩
      (.cut 20 ⟨0,702265,720683,0⟩
        (.tip 1 [])
        (.tip 1 [(72,96),(170,84)])
        (.cut 188 ⟨769592,706551,0,0⟩
          (.tip 1 [(72,86),(170,84),(57,83)])
          (.tip 1 [(15,86),(170,84),(57,31)])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 []))
      (.cut 31 ⟨775260,0,720183,0⟩
        (.tip 1 [(72,96),(170,84)])
        (.tip 1 [])
        (.tip 1 [(170,84),(57,31)])
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 []))
    (.cut 31 ⟨775260,0,720183,0⟩
      (.tip 1 [(72,96),(170,84)])
      (.tip 1 [])
      (.cut 311 ⟨792545,0,0,671611⟩
        (.cut 11 ⟨789578,694200,0,0⟩
          (.cut 310 ⟨785828,0,0,674336⟩
            (.tip 1 [(170,84),(57,31)])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(25,31),(202,405)]))
          (.cut 310 ⟨785828,0,0,674336⟩
            (.tip 1 [(170,84),(57,31)])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(72,23)]))
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 [])
        (.cut 406 ⟨792545,692363,0,0⟩
          (.tip 1 [(72,23),(155,11)])
          (.cut 23 ⟨793061,0,711228,0⟩
            (.tip 1 [(72,23)])
            (.tip 1 [])
            (.tip 1 [(25,23),(202,37)])
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 [])))
      (.tip 1 []))
    (.tip 1 [])
    (.tip 1 []))

private theorem block24Checked :
    decision ⟨800536,710848,743221,683870⟩ block24 = true := by
  decide +kernel

private def block25 : Branch :=
  (.cut 31 ⟨775260,0,720183,0⟩
    (.tip 1 [(170,84),(57,31)])
    (.tip 1 [])
    (.tip 1 [(170,84),(57,23)])
    (.tip 1 []))

private theorem block25Checked :
    decision ⟨793060,688812,743221,683870⟩ block25 = true := by
  decide +kernel

private def block26 : Branch :=
  (.cut 312 ⟨800537,0,0,669321⟩
    (.cut 311 ⟨792545,0,0,671611⟩
      (.tip 1 [(170,84)])
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(72,23)]))
    (.tip 1 [])
    (.tip 1 [])
    (.tip 1 [(25,23),(202,36)]))

private theorem block26Checked :
    decision ⟨805574,688812,711227,683870⟩ block26 = true := by
  decide +kernel

private def block27 : Branch :=
  (.cut 417 ⟨805575,0,704681,0⟩
    (.tip 1 [(25,23),(202,36)])
    (.tip 1 [])
    (.cut 408 ⟨805575,686996,0,0⟩
      (.tip 1 [(202,36)])
      (.tip 1 [(72,29)])
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 []))

private theorem block27Checked :
    decision ⟨809983,688812,711227,668363⟩ block27 = true := by
  decide +kernel

private def block28 : Branch :=
  (.cut 408 ⟨805575,686996,0,0⟩
    (.tip 1 [(202,36)])
    (.tip 1 [])
    (.tip 1 [])
    (.tip 1 []))

private theorem block28Checked :
    decision ⟨809983,688812,701067,668363⟩ block28 = true := by
  decide +kernel

private def block29 : Branch :=
  (.cut 315 ⟨812732,0,0,667407⟩
    (.cut 314 ⟨809984,0,0,667819⟩
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 [])
    (.tip 1 [])
    (.cut 410 ⟨812732,684933,0,0⟩
      (.tip 1 [])
      (.cut 419 ⟨812732,0,699535,0⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 [])))

private theorem block29Checked :
    decision ⟨814168,685654,701067,668363⟩ block29 = true := by
  decide +kernel

private def block30 : Branch :=
  (.cut 410 ⟨812732,684933,0,0⟩
    (.tip 1 [])
    (.cut 419 ⟨812732,0,699535,0⟩
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 [])
    (.tip 1 []))

private theorem block30Checked :
    decision ⟨814168,685654,701067,666986⟩ block30 = true := by
  decide +kernel

private def block31 : Branch :=
  (.tip 1 [(72,419)])

private theorem block31Checked :
    decision ⟨814168,684588,701067,666986⟩ block31 = true := by
  decide +kernel

private def block32 : Branch :=
  (.tip 1 [])

private theorem block32Checked :
    decision ⟨814989,684588,698902,666986⟩ block32 = true := by
  decide +kernel

private def block33 : Branch :=
  (.cut 412 ⟨814990,684403,0,0⟩
    (.tip 1 [])
    (.cut 421 ⟨814990,0,698589,0⟩
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 [])
    (.tip 1 []))

private theorem block33Checked :
    decision ⟨815425,684588,698902,666758⟩ block33 = true := by
  decide +kernel

private def block34 : Branch :=
  (.cut 421 ⟨814990,0,698589,0⟩
    (.tip 1 [])
    (.tip 1 [])
    (.tip 1 [])
    (.tip 1 []))

private theorem block34Checked :
    decision ⟨815425,684306,698902,666758⟩ block34 = true := by
  decide +kernel

private def block35 : Branch :=
  (.cut 319 ⟨815648,0,0,666582⟩
    (.cut 318 ⟨815426,0,0,666641⟩
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 [])
    (.tip 1 [])
    (.cut 232 ⟨815867,684170,0,0⟩
      (.cut 415 ⟨815759,684235,0,0⟩
        (.cut 414 ⟨815648,684259,0,0⟩
          (.tip 1 [])
          (.cut 423 ⟨815648,0,698361,0⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 []))
        (.cut 424 ⟨815759,0,698325,0⟩
          (.cut 423 ⟨815648,0,698361,0⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])
          (.cut 321 ⟨815814,0,0,666539⟩
            (.cut 320 ⟨815759,0,0,666553⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 [])
            (.cut 231 ⟨815840,684202,0,0⟩
              (.cut 416 ⟨815814,684223,0,0⟩
                (.tip 1 [])
                (.cut 425 ⟨815814,0,698307,0⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 []))
                (.tip 1 [])
                (.tip 1 []))
              (.cut 426 ⟨815840,0,698298,0⟩
                (.tip 1 [(72,425)])
                (.tip 1 [])
                (.cut 322 ⟨815840,0,0,666532⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 []))
                (.tip 1 []))
              (.tip 1 [])
              (.tip 1 [])))
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))
      (.cut 426 ⟨815840,0,698298,0⟩
        (.cut 424 ⟨815759,0,698325,0⟩
          (.tip 1 [(72,423)])
          (.tip 1 [])
          (.tip 1 [(155,320),(72,425)])
          (.tip 1 []))
        (.tip 1 [])
        (.cut 234 ⟨815952,684068,0,0⟩
          (.cut 323 ⟨815867,0,0,666525⟩
            (.cut 321 ⟨815814,0,0,666539⟩
              (.tip 1 [(170,320)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(170,322)]))
            (.tip 1 [])
            (.tip 1 [])
            (.cut 233 ⟨815903,684127,0,0⟩
              (.cut 427 ⟨815867,0,698290,0⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 []))
              (.cut 428 ⟨815903,0,698278,0⟩
                (.tip 1 [(72,427)])
                (.tip 1 [])
                (.cut 324 ⟨815903,0,0,666516⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 []))
                (.tip 1 []))
              (.tip 1 [])
              (.tip 1 [])))
          (.cut 325 ⟨815952,0,0,666503⟩
            (.cut 324 ⟨815903,0,0,666516⟩
              (.tip 1 [(155,320),(72,427)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(72,427)]))
            (.tip 1 [])
            (.tip 1 [])
            (.cut 429 ⟨815952,0,698263,0⟩
              (.tip 1 [(72,427)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [])))
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 [])))

private theorem block35Checked :
    decision ⟨816018,684306,698435,666758⟩ block35 = true := by
  decide +kernel

private def block36 : Branch :=
  (.cut 422 ⟨815426,0,698436,0⟩ block34 (.tip 1 []) block35 (.tip 1 []))

private theorem block36Checked :
    decision ⟨816018,684306,698902,666758⟩ block36 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block34Checked)
    (Or.inl rfl)
    (Or.inr block35Checked)
    (Or.inl rfl)

private def block37 : Branch :=
  (.cut 413 ⟨815426,684307,0,0⟩ block33 block36 (.tip 1 []) (.tip 1 []))

private theorem block37Checked :
    decision ⟨816018,684588,698902,666758⟩ block37 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block33Checked)
    (Or.inr block36Checked)
    (Or.inl rfl)
    (Or.inl rfl)

private def block38 : Branch :=
  (.cut 317 ⟨814990,0,0,666759⟩ block32 (.tip 1 []) (.tip 1 []) block37)

private theorem block38Checked :
    decision ⟨816018,684588,698902,666986⟩ block38 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block32Checked)
    (Or.inl rfl)
    (Or.inl rfl)
    (Or.inr block37Checked)

private def block39 : Branch :=
  (.cut 320 ⟨815759,0,0,666553⟩
    (.cut 318 ⟨815426,0,0,666641⟩
      (.tip 1 [(155,317),(72,421)])
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(155,319),(72,421)]))
    (.tip 1 [])
    (.tip 1 [])
    (.cut 428 ⟨815903,0,698278,0⟩
      (.cut 423 ⟨815648,0,698361,0⟩
        (.tip 1 [(72,421)])
        (.tip 1 [])
        (.tip 1 [(155,321),(72,424)])
        (.tip 1 []))
      (.tip 1 [])
      (.cut 237 ⟨816234,683733,0,0⟩
        (.cut 236 ⟨816111,683879,0,0⟩
          (.cut 326 ⟨816019,0,0,666485⟩
            (.tip 1 [(155,321),(72,429)])
            (.tip 1 [])
            (.tip 1 [])
            (.cut 430 ⟨816019,0,698241,0⟩
              (.tip 1 [(72,429)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [])))
          (.cut 327 ⟨816111,0,0,666462⟩
            (.tip 1 [(155,321),(72,429)])
            (.tip 1 [])
            (.tip 1 [])
            (.cut 431 ⟨816111,0,698213,0⟩
              (.tip 1 [(72,429)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [])))
          (.tip 1 [])
          (.tip 1 []))
        (.cut 238 ⟨816400,683539,0,0⟩
          (.cut 328 ⟨816234,0,0,666430⟩
            (.tip 1 [(155,321),(72,429)])
            (.tip 1 [])
            (.tip 1 [])
            (.cut 432 ⟨816234,0,698175,0⟩
              (.tip 1 [(72,429)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [])))
          (.cut 329 ⟨816400,0,0,666388⟩
            (.tip 1 [(155,321),(72,429)])
            (.tip 1 [])
            (.tip 1 [])
            (.cut 433 ⟨816400,0,698125,0⟩
              (.tip 1 [(72,429)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [])))
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])))

private theorem block39Checked :
    decision ⟨816619,683987,698902,666986⟩ block39 = true := by
  decide +kernel

private def block40 : Branch :=
  (.cut 235 ⟨816019,683988,0,0⟩ block38 block39 (.tip 1 []) (.tip 1 []))

private theorem block40Checked :
    decision ⟨816619,684588,698902,666986⟩ block40 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block38Checked)
    (Or.inr block39Checked)
    (Or.inl rfl)
    (Or.inl rfl)

private def block41 : Branch :=
  (.cut 420 ⟨814169,0,698903,0⟩ block31 (.tip 1 []) block40 (.tip 1 []))

private theorem block41Checked :
    decision ⟨816619,684588,701067,666986⟩ block41 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block31Checked)
    (Or.inl rfl)
    (Or.inr block40Checked)
    (Or.inl rfl)

private def block42 : Branch :=
  (.cut 411 ⟨814169,684589,0,0⟩ block30 block41 (.tip 1 []) (.tip 1 []))

private theorem block42Checked :
    decision ⟨816619,685654,701067,666986⟩ block42 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block30Checked)
    (Or.inr block41Checked)
    (Or.inl rfl)
    (Or.inl rfl)

private def block43 : Branch :=
  (.cut 424 ⟨815759,0,698325,0⟩
    (.cut 421 ⟨814990,0,698589,0⟩
      (.tip 1 [(72,419)])
      (.tip 1 [])
      (.tip 1 [(155,317),(72,422)])
      (.tip 1 []))
    (.tip 1 [])
    (.cut 242 ⟨817750,682028,0,0⟩
      (.cut 330 ⟨816620,0,0,666332⟩
        (.cut 327 ⟨816111,0,0,666462⟩
          (.tip 1 [(155,317),(72,425)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(155,328),(72,425)]))
        (.tip 1 [])
        (.tip 1 [])
        (.cut 241 ⟨817281,682540,0,0⟩
          (.cut 240 ⟨816908,682956,0,0⟩
            (.cut 434 ⟨816620,0,698061,0⟩
              (.tip 1 [(72,425)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 []))
            (.cut 435 ⟨816908,0,697980,0⟩
              (.tip 1 [(72,425)])
              (.tip 1 [])
              (.cut 331 ⟨816908,0,0,666260⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 []))
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 []))
          (.cut 436 ⟨817281,0,697881,0⟩
            (.tip 1 [(155,331),(72,425)])
            (.tip 1 [])
            (.cut 332 ⟨817281,0,0,666169⟩
              (.tip 1 [(170,331)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 [])))
      (.cut 333 ⟨817750,0,0,666057⟩
        (.cut 331 ⟨816908,0,0,666260⟩
          (.tip 1 [(155,317),(72,425)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(155,332),(72,425)]))
        (.tip 1 [])
        (.tip 1 [])
        (.cut 243 ⟨818326,681419,0,0⟩
          (.cut 437 ⟨817750,0,697766,0⟩
            (.tip 1 [(72,425)])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 []))
          (.cut 438 ⟨818326,0,697636,0⟩
            (.tip 1 [(72,425)])
            (.tip 1 [])
            (.cut 334 ⟨818326,0,0,665922⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 [])))
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 []))

private theorem block43Checked :
    decision ⟨819010,683284,701067,666986⟩ block43 = true := by
  decide +kernel

private def block44 : Branch :=
  (.cut 239 ⟨816620,683285,0,0⟩ block42 block43 (.tip 1 []) (.tip 1 []))

private theorem block44Checked :
    decision ⟨819010,685654,701067,666986⟩ block44 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block42Checked)
    (Or.inr block43Checked)
    (Or.inl rfl)
    (Or.inl rfl)

private def block45 : Branch :=
  (.cut 316 ⟨814169,0,0,666987⟩ block29 (.tip 1 []) (.tip 1 []) block44)

private theorem block45Checked :
    decision ⟨819010,685654,701067,668363⟩ block45 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block29Checked)
    (Or.inl rfl)
    (Or.inl rfl)
    (Or.inr block44Checked)

private def block46 : Branch :=
  (.cut 409 ⟨809984,685655,0,0⟩ block28 block45 (.tip 1 []) (.tip 1 []))

private theorem block46Checked :
    decision ⟨819010,688812,701067,668363⟩ block46 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block28Checked)
    (Or.inr block45Checked)
    (Or.inl rfl)
    (Or.inl rfl)

private def block47 : Branch :=
  (.cut 418 ⟨809984,0,701068,0⟩ block27 (.tip 1 []) block46 (.tip 1 []))

private theorem block47Checked :
    decision ⟨819010,688812,711227,668363⟩ block47 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block27Checked)
    (Or.inl rfl)
    (Or.inr block46Checked)
    (Or.inl rfl)

private def block48 : Branch :=
  (.cut 419 ⟨812732,0,699535,0⟩
    (.tip 1 [(155,314),(72,29)])
    (.tip 1 [])
    (.tip 1 [(155,314),(72,420)])
    (.tip 1 []))

private theorem block48Checked :
    decision ⟨816399,680719,711227,668363⟩ block48 = true := by
  decide +kernel

private def block49 : Branch :=
  (.cut 334 ⟨818326,0,0,665922⟩
    (.cut 330 ⟨816620,0,0,666332⟩
      (.tip 1 [(170,314)])
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(155,331),(72,434)]))
    (.tip 1 [])
    (.tip 1 [])
    (.cut 247 ⟨821513,678377,0,0⟩
      (.cut 246 ⟨820638,679160,0,0⟩
        (.cut 245 ⟨819791,679955,0,0⟩
          (.cut 439 ⟨819011,0,697501,0⟩
            (.tip 1 [(72,434)])
            (.tip 1 [])
            (.cut 335 ⟨819011,0,0,665768⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 []))
          (.cut 336 ⟨819791,0,0,665600⟩
            (.tip 1 [(155,335),(72,434)])
            (.tip 1 [])
            (.tip 1 [])
            (.cut 440 ⟨819791,0,697371,0⟩
              (.tip 1 [(72,434)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [])))
          (.tip 1 [])
          (.tip 1 []))
        (.cut 337 ⟨820638,0,0,665425⟩
          (.tip 1 [(155,335),(72,434)])
          (.tip 1 [])
          (.tip 1 [])
          (.cut 441 ⟨820638,0,697259,0⟩
            (.tip 1 [(72,434)])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [])))
        (.tip 1 [])
        (.tip 1 []))
      (.cut 249 ⟨823147,677006,0,0⟩
        (.cut 338 ⟨821513,0,0,665255⟩
          (.tip 1 [(155,335),(72,434)])
          (.tip 1 [])
          (.tip 1 [])
          (.cut 248 ⟨822364,677648,0,0⟩
            (.cut 442 ⟨821513,0,697173,0⟩
              (.tip 1 [(72,434)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 []))
            (.cut 443 ⟨822364,0,697120,0⟩
              (.tip 1 [(72,434)])
              (.tip 1 [])
              (.cut 339 ⟨822364,0,0,665098⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 []))
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 [])))
        (.cut 340 ⟨823147,0,0,664961⟩
          (.cut 339 ⟨822364,0,0,665098⟩
            (.tip 1 [(155,335),(72,434)])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(72,434)]))
          (.tip 1 [])
          (.tip 1 [])
          (.cut 250 ⟨823828,676469,0,0⟩
            (.cut 444 ⟨823147,0,697096,0⟩
              (.tip 1 [(72,434)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 []))
            (.cut 374 ⟨823828,0,696732,0⟩
              (.tip 1 [(72,434)])
              (.tip 1 [])
              (.tip 1 [(155,341),(72,35)])
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 [])))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 [])))

private theorem block49Checked :
    decision ⟨824505,680719,698124,668363⟩ block49 = true := by
  decide +kernel

private def block50 : Branch :=
  (.cut 339 ⟨822364,0,0,665098⟩
    (.cut 336 ⟨819791,0,0,665600⟩
      (.tip 1 [(155,314),(72,434)])
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(155,337),(72,434)]))
    (.tip 1 [])
    (.tip 1 [])
    (.cut 35 ⟨825008,0,693885,0⟩
      (.cut 35 ⟨824222,0,694671,0⟩
        (.tip 1 [(155,340),(72,35)])
        (.tip 1 [])
        (.tip 1 [(155,340),(72,35)])
        (.tip 1 []))
      (.tip 1 [])
      (.cut 449 ⟨827712,673593,0,0⟩
        (.cut 252 ⟨825790,675021,0,0⟩
          (.cut 342 ⟨824506,0,0,664742⟩
            (.tip 1 [(170,340)])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(72,35)]))
          (.cut 253 ⟨826918,674253,0,0⟩
            (.cut 343 ⟨825790,0,0,664555⟩
              (.tip 1 [(155,340),(72,35)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(72,35)]))
            (.cut 344 ⟨826918,0,0,664407⟩
              (.tip 1 [(155,340),(72,35)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(72,35)]))
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 []))
        (.cut 345 ⟨827712,0,0,664313⟩
          (.tip 1 [(155,340),(72,35)])
          (.tip 1 [])
          (.tip 1 [])
          (.cut 451 ⟨828971,672437,0,0⟩
            (.cut 450 ⟨828370,672979,0,0⟩
              (.tip 1 [(72,35)])
              (.cut 346 ⟨828370,0,0,664240⟩
                (.tip 1 [(72,35)])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(72,35)]))
              (.tip 1 [])
              (.tip 1 []))
            (.cut 375 ⟨828971,0,693337,0⟩
              (.tip 1 [(155,346),(72,35)])
              (.tip 1 [])
              (.cut 347 ⟨828971,0,0,664178⟩
                (.tip 1 [(170,346)])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 []))
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 [])))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])))

private theorem block50Checked :
    decision ⟨829672,675951,698124,668363⟩ block50 = true := by
  decide +kernel

private def block51 : Branch :=
  (.cut 251 ⟨824506,675952,0,0⟩ block49 block50 (.tip 1 []) (.tip 1 []))

private theorem block51Checked :
    decision ⟨829672,680719,698124,668363⟩ block51 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block49Checked)
    (Or.inr block50Checked)
    (Or.inl rfl)
    (Or.inl rfl)

private def block52 : Branch :=
  (.cut 341 ⟨823828,0,0,664849⟩
    (.tip 1 [(155,314),(72,434)])
    (.tip 1 [])
    (.tip 1 [])
    (.tip 1 [(155,342),(72,35)]))

private theorem block52Checked :
    decision ⟨826917,671823,698124,668363⟩ block52 = true := by
  decide +kernel

private def block53 : Branch :=
  (.cut 375 ⟨828971,0,693337,0⟩
    (.cut 35 ⟨825008,0,693885,0⟩
      (.tip 1 [(72,35)])
      (.tip 1 [])
      (.tip 1 [(155,345),(72,35)])
      (.tip 1 []))
    (.tip 1 [])
    (.cut 453 ⟨830501,671129,0,0⟩
      (.cut 376 ⟨829673,0,692608,0⟩
        (.tip 1 [(170,345)])
        (.tip 1 [])
        (.cut 348 ⟨829673,0,0,664110⟩
          (.tip 1 [(170,345)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 []))
      (.cut 377 ⟨830501,0,691816,0⟩
        (.tip 1 [(155,345),(72,376)])
        (.tip 1 [])
        (.cut 349 ⟨830501,0,0,664039⟩
          (.tip 1 [(170,345)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 []))

private theorem block53Checked :
    decision ⟨831422,671823,698124,664406⟩ block53 = true := by
  decide +kernel

private def block54 : Branch :=
  (.cut 455 ⟨832390,669649,0,0⟩
    (.cut 454 ⟨831423,670389,0,0⟩
      (.cut 453 ⟨830501,671129,0,0⟩
        (.tip 1 [(170,345)])
        (.cut 349 ⟨830501,0,0,664039⟩
          (.tip 1 [(170,345)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))
      (.cut 350 ⟨831423,0,0,663968⟩
        (.tip 1 [(170,345)])
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 []))
    (.cut 456 ⟨833338,668958,0,0⟩
      (.cut 351 ⟨832390,0,0,663905⟩
        (.tip 1 [(170,345)])
        (.tip 1 [])
        (.tip 1 [])
        (.cut 379 ⟨832390,0,690247,0⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [])))
      (.cut 380 ⟨833338,0,689566,0⟩
        (.cut 351 ⟨832390,0,0,663905⟩
          (.tip 1 [(170,345)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(72,379)]))
        (.tip 1 [])
        (.cut 352 ⟨833338,0,0,663854⟩
          (.tip 1 [(170,345)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 [])
    (.tip 1 []))

private theorem block54Checked :
    decision ⟨834207,671823,691011,664406⟩ block54 = true := by
  decide +kernel

private def block55 : Branch :=
  (.cut 381 ⟨834208,0,688996,0⟩
    (.cut 380 ⟨833338,0,689566,0⟩
      (.tip 1 [(155,345),(72,379)])
      (.tip 1 [])
      (.tip 1 [(170,345)])
      (.tip 1 []))
    (.tip 1 [])
    (.cut 255 ⟨835077,0,0,663390⟩
      (.cut 254 ⟨834208,0,0,663654⟩
        (.tip 1 [(170,345)])
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 [])
      (.cut 459 ⟨835957,667211,0,0⟩
        (.cut 458 ⟨835077,667772,0,0⟩
          (.tip 1 [])
          (.cut 382 ⟨835077,0,688474,0⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 []))
        (.cut 383 ⟨835957,0,687992,0⟩
          (.tip 1 [(72,382)])
          (.tip 1 [])
          (.cut 256 ⟨835957,0,0,663131⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 [])))
    (.tip 1 []))

private theorem block55Checked :
    decision ⟨836802,668351,691011,664406⟩ block55 = true := by
  decide +kernel

private def block56 : Branch :=
  (.cut 256 ⟨835957,0,0,663131⟩
    (.cut 382 ⟨835077,0,688474,0⟩
      (.tip 1 [(155,345),(72,379)])
      (.tip 1 [])
      (.tip 1 [(170,345)])
      (.tip 1 []))
    (.tip 1 [])
    (.tip 1 [])
    (.cut 383 ⟨835957,0,687992,0⟩
      (.tip 1 [(72,379)])
      (.tip 1 [])
      (.cut 462 ⟨838252,665862,0,0⟩
        (.cut 461 ⟨837577,666242,0,0⟩
          (.cut 257 ⟨836803,0,0,662890⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [])
            (.cut 384 ⟨836803,0,687569,0⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [])))
          (.cut 258 ⟨837577,0,0,662677⟩
            (.tip 1 [(155,257),(72,384)])
            (.tip 1 [])
            (.tip 1 [])
            (.cut 385 ⟨837577,0,687215,0⟩
              (.tip 1 [(72,384)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [])))
          (.tip 1 [])
          (.tip 1 []))
        (.cut 259 ⟨838252,0,0,662497⟩
          (.cut 258 ⟨837577,0,0,662677⟩
            (.tip 1 [(155,257),(72,384)])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(72,384)]))
          (.tip 1 [])
          (.tip 1 [])
          (.cut 464 ⟨839268,665314,0,0⟩
            (.cut 463 ⟨838815,665555,0,0⟩
              (.cut 386 ⟨838252,0,686931,0⟩
                (.tip 1 [(72,384)])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 []))
              (.cut 387 ⟨838815,0,686711,0⟩
                (.tip 1 [(72,24)])
                (.tip 1 [])
                (.cut 260 ⟨838815,0,0,662350⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 []))
                (.tip 1 []))
              (.tip 1 [])
              (.tip 1 []))
            (.cut 261 ⟨839268,0,0,662234⟩
              (.cut 387 ⟨838815,0,686711,0⟩
                (.tip 1 [(72,24)])
                (.tip 1 [])
                (.tip 1 [(170,260)])
                (.tip 1 []))
              (.tip 1 [])
              (.tip 1 [])
              (.cut 196 ⟨839622,665058,0,0⟩
                (.cut 388 ⟨839268,0,686544,0⟩
                  (.tip 1 [(72,24)])
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 []))
                (.cut 389 ⟨839622,0,686421,0⟩
                  (.tip 1 [(72,24)])
                  (.tip 1 [])
                  (.cut 262 ⟨839622,0,0,662146⟩
                    (.tip 1 [])
                    (.tip 1 [])
                    (.tip 1 [])
                    (.tip 1 []))
                  (.tip 1 []))
                (.tip 1 [])
                (.tip 1 [])))
            (.tip 1 [])
            (.tip 1 [])))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])))

private theorem block56Checked :
    decision ⟨839954,666694,691011,664406⟩ block56 = true := by
  decide +kernel

private def block57 : Branch :=
  (.cut 460 ⟨836803,666695,0,0⟩ block55 block56 (.tip 1 []) (.tip 1 []))

private theorem block57Checked :
    decision ⟨839954,668351,691011,664406⟩ block57 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block55Checked)
    (Or.inr block56Checked)
    (Or.inl rfl)
    (Or.inl rfl)

private def block58 : Branch :=
  (.cut 457 ⟨834208,668352,0,0⟩ block54 block57 (.tip 1 []) (.tip 1 []))

private theorem block58Checked :
    decision ⟨839954,671823,691011,664406⟩ block58 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block54Checked)
    (Or.inr block57Checked)
    (Or.inl rfl)
    (Or.inl rfl)

private def block59 : Branch :=
  (.cut 378 ⟨831423,0,691012,0⟩ block53 (.tip 1 []) block58 (.tip 1 []))

private theorem block59Checked :
    decision ⟨839954,671823,698124,664406⟩ block59 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block53Checked)
    (Or.inl rfl)
    (Or.inr block58Checked)
    (Or.inl rfl)

private def block60 : Branch :=
  (.cut 344 ⟨826918,0,0,664407⟩ block52 (.tip 1 []) (.tip 1 []) block59)

private theorem block60Checked :
    decision ⟨839954,671823,698124,668363⟩ block60 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block52Checked)
    (Or.inl rfl)
    (Or.inl rfl)
    (Or.inr block59Checked)

private def block61 : Branch :=
  (.cut 452 ⟨829673,671824,0,0⟩ block51 block60 (.tip 1 []) (.tip 1 []))

private theorem block61Checked :
    decision ⟨839954,680719,698124,668363⟩ block61 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block51Checked)
    (Or.inr block60Checked)
    (Or.inl rfl)
    (Or.inl rfl)

private def block62 : Branch :=
  (.cut 433 ⟨816400,0,698125,0⟩ block48 (.tip 1 []) block61 (.tip 1 []))

private theorem block62Checked :
    decision ⟨839954,680719,711227,668363⟩ block62 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block48Checked)
    (Or.inl rfl)
    (Or.inr block61Checked)
    (Or.inl rfl)

private def block63 : Branch :=
  (.cut 244 ⟨819011,680720,0,0⟩ block47 block62 (.tip 1 []) (.tip 1 []))

private theorem block63Checked :
    decision ⟨839954,688812,711227,668363⟩ block63 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block47Checked)
    (Or.inr block62Checked)
    (Or.inl rfl)
    (Or.inl rfl)

private def block64 : Branch :=
  (.cut 313 ⟨805575,0,0,668364⟩ block26 (.tip 1 []) (.tip 1 []) block63)

private theorem block64Checked :
    decision ⟨839954,688812,711227,683870⟩ block64 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block26Checked)
    (Or.inl rfl)
    (Or.inl rfl)
    (Or.inr block63Checked)

private def block65 : Branch :=
  (.cut 23 ⟨793061,0,711228,0⟩ block25 (.tip 1 []) block64 (.tip 1 []))

private theorem block65Checked :
    decision ⟨839954,688812,743221,683870⟩ block65 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block25Checked)
    (Or.inl rfl)
    (Or.inr block64Checked)
    (Or.inl rfl)

private def block66 : Branch :=
  (.cut 407 ⟨800537,688813,0,0⟩ block24 block65 (.tip 1 []) (.tip 1 []))

private theorem block66Checked :
    decision ⟨839954,710848,743221,683870⟩ block66 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block24Checked)
    (Or.inr block65Checked)
    (Or.inl rfl)
    (Or.inl rfl)

private def block67 : Branch :=
  (.cut 418 ⟨809984,0,701068,0⟩
    (.tip 1 [(170,84),(57,23)])
    (.tip 1 [])
    (.cut 315 ⟨812732,0,0,667407⟩
      (.tip 1 [(170,84)])
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(155,316),(72,22)]))
    (.tip 1 []))

private theorem block67Checked :
    decision ⟨825007,664782,743221,683870⟩ block67 = true := by
  decide +kernel

private def block68 : Branch :=
  (.cut 341 ⟨823828,0,0,664849⟩
    (.tip 1 [(170,84)])
    (.tip 1 [])
    (.tip 1 [])
    (.cut 382 ⟨835077,0,688474,0⟩
      (.tip 1 [(155,342),(72,35)])
      (.tip 1 [])
      (.tip 1 [(155,13),(72,383)])
      (.tip 1 [])))

private theorem block68Checked :
    decision ⟨836802,664782,693885,683870⟩ block68 = true := by
  decide +kernel

private def block69 : Branch :=
  (.cut 384 ⟨836803,0,687569,0⟩
    (.tip 1 [(72,35)])
    (.tip 1 [])
    (.cut 263 ⟨839955,0,0,662063⟩
      (.cut 261 ⟨839268,0,0,662234⟩
        (.tip 1 [(155,258),(72,24)])
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(155,262),(72,24)]))
      (.tip 1 [])
      (.tip 1 [])
      (.cut 199 ⟨840761,664132,0,0⟩
        (.cut 354 ⟨840323,0,685897,0⟩
          (.cut 353 ⟨839955,0,686228,0⟩
            (.tip 1 [(72,24)])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])
          (.cut 198 ⟨840323,664483,0,0⟩
            (.tip 1 [])
            (.cut 264 ⟨840323,0,0,661974⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 []))
        (.cut 355 ⟨840761,0,685518,0⟩
          (.cut 354 ⟨840323,0,685897,0⟩
            (.tip 1 [(72,24)])
            (.tip 1 [])
            (.tip 1 [(170,264)])
            (.tip 1 []))
          (.tip 1 [])
          (.cut 200 ⟨841273,663730,0,0⟩
            (.cut 265 ⟨840761,0,0,661869⟩
              (.tip 1 [(170,264)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 []))
            (.cut 266 ⟨841273,0,0,661749⟩
              (.tip 1 [(170,264)])
              (.tip 1 [])
              (.tip 1 [])
              (.cut 356 ⟨841273,0,685094,0⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [])))
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 [])))
    (.tip 1 []))

private theorem block69Checked :
    decision ⟨841854,664782,693885,662889⟩ block69 = true := by
  decide +kernel

private def block70 : Branch :=
  (.cut 202 ⟨842499,662799,0,0⟩
    (.cut 264 ⟨840323,0,0,661974⟩
      (.cut 262 ⟨839622,0,0,662146⟩
        (.tip 1 [(170,258)])
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(170,263)]))
      (.tip 1 [])
      (.tip 1 [])
      (.cut 200 ⟨841273,663730,0,0⟩
        (.cut 199 ⟨840761,664132,0,0⟩
          (.tip 1 [(202,198)])
          (.tip 1 [(170,265)])
          (.tip 1 [])
          (.tip 1 []))
        (.cut 201 ⟨841855,663282,0,0⟩
          (.cut 266 ⟨841273,0,0,661749⟩
            (.tip 1 [(170,265)])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 []))
          (.cut 267 ⟨841855,0,0,661616⟩
            (.tip 1 [(170,265)])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 [])))
    (.cut 268 ⟨842499,0,0,661473⟩
      (.cut 266 ⟨841273,0,0,661749⟩
        (.tip 1 [(170,258)])
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(170,267)]))
      (.tip 1 [])
      (.tip 1 [])
      (.cut 204 ⟨843901,661789,0,0⟩
        (.cut 203 ⟨843188,662295,0,0⟩
          (.cut 358 ⟨842499,0,684153,0⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 []))
          (.cut 359 ⟨843188,0,683668,0⟩
            (.tip 1 [(72,358)])
            (.tip 1 [])
            (.cut 269 ⟨843188,0,0,661325⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 []))
        (.cut 360 ⟨843901,0,683196,0⟩
          (.tip 1 [(155,269),(72,358)])
          (.tip 1 [])
          (.cut 205 ⟨844612,661297,0,0⟩
            (.cut 270 ⟨843901,0,0,661177⟩
              (.tip 1 [(170,269)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 []))
            (.cut 271 ⟨844612,0,0,661035⟩
              (.tip 1 [(170,269)])
              (.tip 1 [])
              (.tip 1 [])
              (.cut 361 ⟨844612,0,682755,0⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [])))
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 [])))
    (.tip 1 [])
    (.tip 1 []))

private theorem block70Checked :
    decision ⟨845295,664782,684633,662889⟩ block70 = true := by
  decide +kernel

private def block71 : Branch :=
  (.cut 269 ⟨843188,0,0,661325⟩
    (.tip 1 [(155,258),(72,358)])
    (.tip 1 [])
    (.tip 1 [])
    (.tip 1 [(155,270),(72,358)]))

private theorem block71Checked :
    decision ⟨844611,660837,684633,662889⟩ block71 = true := by
  decide +kernel

private def block72 : Branch :=
  (.cut 362 ⟨845296,0,682357,0⟩
    (.cut 361 ⟨844612,0,682755,0⟩
      (.tip 1 [(72,358)])
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 [])
    (.cut 208 ⟨846498,660060,0,0⟩
      (.cut 207 ⟨845930,660423,0,0⟩
        (.cut 272 ⟨845296,0,0,660903⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 []))
        (.cut 273 ⟨845930,0,0,660785⟩
          (.tip 1 [(170,272)])
          (.tip 1 [])
          (.tip 1 [])
          (.cut 363 ⟨845930,0,682009,0⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [])))
        (.tip 1 [])
        (.tip 1 []))
      (.cut 274 ⟨846498,0,0,660683⟩
        (.tip 1 [(155,272),(72,363)])
        (.tip 1 [])
        (.tip 1 [])
        (.cut 210 ⟨847406,659498,0,0⟩
          (.cut 365 ⟨846991,0,681471,0⟩
            (.cut 364 ⟨846498,0,681714,0⟩
              (.tip 1 [(72,363)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 [])
            (.cut 209 ⟨846991,659752,0,0⟩
              (.tip 1 [])
              (.cut 275 ⟨846991,0,0,660597⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 []))
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 []))
          (.cut 366 ⟨847406,0,681276,0⟩
            (.cut 365 ⟨846991,0,681471,0⟩
              (.tip 1 [(72,363)])
              (.tip 1 [])
              (.tip 1 [(170,275)])
              (.tip 1 []))
            (.tip 1 [])
            (.cut 211 ⟨847747,659291,0,0⟩
              (.cut 276 ⟨847406,0,0,660527⟩
                (.tip 1 [(170,275)])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 []))
              (.cut 277 ⟨847747,0,0,660470⟩
                (.tip 1 [(170,275)])
                (.tip 1 [])
                (.tip 1 [])
                (.cut 367 ⟨847747,0,681121,0⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [])))
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 [])))
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 []))

private theorem block72Checked :
    decision ⟨848022,660837,684633,661034⟩ block72 = true := by
  decide +kernel

private def block73 : Branch :=
  (.cut 364 ⟨846498,0,681714,0⟩
    (.tip 1 [(155,272),(72,358)])
    (.tip 1 [])
    (.tip 1 [(155,272),(72,365)])
    (.tip 1 []))

private theorem block73Checked :
    decision ⟨847405,659126,684633,661034⟩ block73 = true := by
  decide +kernel

private def block74 : Branch :=
  (.cut 277 ⟨847747,0,0,660470⟩
    (.cut 276 ⟨847406,0,0,660527⟩
      (.tip 1 [(170,272)])
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 [])
    (.tip 1 [])
    (.cut 368 ⟨848023,0,680999,0⟩
      (.tip 1 [(72,367)])
      (.tip 1 [])
      (.cut 278 ⟨848023,0,0,660425⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])))

private theorem block74Checked :
    decision ⟨848240,659126,681275,661034⟩ block74 = true := by
  decide +kernel

private def block75 : Branch :=
  (.cut 215 ⟨848544,658821,0,0⟩
    (.cut 369 ⟨848241,0,680906,0⟩
      (.cut 368 ⟨848023,0,680999,0⟩
        (.tip 1 [(72,367)])
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])
      (.cut 214 ⟨848412,658898,0,0⟩
        (.cut 213 ⟨848241,658998,0,0⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 []))
        (.cut 370 ⟨848412,0,680834,0⟩
          (.tip 1 [])
          (.tip 1 [])
          (.cut 280 ⟨848412,0,0,660363⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 []))
    (.cut 371 ⟨848544,0,680779,0⟩
      (.cut 370 ⟨848412,0,680834,0⟩
        (.tip 1 [(72,367)])
        (.tip 1 [])
        (.tip 1 [(170,280)])
        (.tip 1 []))
      (.tip 1 [])
      (.cut 218 ⟨848780,658684,0,0⟩
        (.cut 216 ⟨848645,658762,0,0⟩
          (.cut 281 ⟨848544,0,0,660343⟩
            (.tip 1 [(170,280)])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 []))
          (.cut 282 ⟨848645,0,0,660327⟩
            (.tip 1 [(170,280)])
            (.tip 1 [])
            (.tip 1 [])
            (.cut 217 ⟨848722,658718,0,0⟩
              (.cut 372 ⟨848645,0,680738,0⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 []))
              (.cut 373 ⟨848722,0,680706,0⟩
                (.tip 1 [(72,372)])
                (.tip 1 [])
                (.cut 283 ⟨848722,0,0,660315⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 []))
                (.tip 1 []))
              (.tip 1 [])
              (.tip 1 [])))
          (.tip 1 [])
          (.tip 1 []))
        (.cut 488 ⟨848902,0,680291,0⟩
          (.cut 283 ⟨848722,0,0,660315⟩
            (.tip 1 [(155,280),(72,372)])
            (.tip 1 [])
            (.tip 1 [])
            (.cut 487 ⟨848826,0,680530,0⟩
              (.cut 486 ⟨848780,0,680680,0⟩
                (.tip 1 [(72,372)])
                (.tip 1 [])
                (.cut 284 ⟨848780,0,0,660306⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 []))
                (.tip 1 []))
              (.tip 1 [])
              (.cut 219 ⟨848826,658658,0,0⟩
                (.tip 1 [(170,284)])
                (.cut 285 ⟨848826,0,0,660299⟩
                  (.tip 1 [(170,284)])
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 []))
                (.tip 1 [])
                (.tip 1 []))
              (.tip 1 [])))
          (.tip 1 [])
          (.cut 286 ⟨848902,0,0,660287⟩
            (.cut 285 ⟨848826,0,0,660299⟩
              (.tip 1 [(170,280)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(202,219)]))
            (.tip 1 [])
            (.tip 1 [])
            (.cut 220 ⟨848902,658614,0,0⟩
              (.tip 1 [(202,219)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [])))
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 []))
    (.tip 1 [])
    (.tip 1 []))

private theorem block75Checked :
    decision ⟨849024,659126,681275,660389⟩ block75 = true := by
  decide +kernel

private def block76 : Branch :=
  (.cut 490 ⟨849218,0,679389,0⟩
    (.cut 488 ⟨848902,0,680291,0⟩
      (.cut 372 ⟨848645,0,680738,0⟩
        (.tip 1 [(155,280),(72,367)])
        (.tip 1 [])
        (.cut 285 ⟨848826,0,0,660299⟩
          (.tip 1 [(155,280),(72,373)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(72,373)]))
        (.tip 1 []))
      (.tip 1 [])
      (.cut 489 ⟨849025,0,679923,0⟩
        (.cut 286 ⟨848902,0,0,660287⟩
          (.tip 1 [(170,280)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [])
        (.cut 287 ⟨849025,0,0,660269⟩
          (.tip 1 [(170,280)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 []))
    (.tip 1 [])
    (.cut 223 ⟨849506,658273,0,0⟩
      (.cut 288 ⟨849218,0,0,660240⟩
        (.tip 1 [(170,280)])
        (.tip 1 [])
        (.tip 1 [])
        (.cut 222 ⟨849218,658435,0,0⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [])))
      (.cut 491 ⟨849506,0,678667,0⟩
        (.tip 1 [(170,280)])
        (.tip 1 [])
        (.cut 289 ⟨849506,0,0,660197⟩
          (.tip 1 [(170,280)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 []))

private theorem block76Checked :
    decision ⟨849910,658543,681275,660389⟩ block76 = true := by
  decide +kernel

private def block77 : Branch :=
  (.cut 221 ⟨849025,658544,0,0⟩ block75 block76 (.tip 1 []) (.tip 1 []))

private theorem block77Checked :
    decision ⟨849910,659126,681275,660389⟩ block77 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block75Checked)
    (Or.inr block76Checked)
    (Or.inl rfl)
    (Or.inl rfl)

private def block78 : Branch :=
  (.cut 224 ⟨849911,658049,0,0⟩
    (.cut 222 ⟨849218,658435,0,0⟩
      (.tip 1 [(25,280),(202,213)])
      (.cut 289 ⟨849506,0,0,660197⟩
        (.tip 1 [(170,280)])
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(202,223)]))
      (.tip 1 [])
      (.tip 1 []))
    (.cut 493 ⟨850439,0,676743,0⟩
      (.cut 290 ⟨849911,0,0,660139⟩
        (.tip 1 [(170,280)])
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])
      (.cut 225 ⟨850439,657762,0,0⟩
        (.tip 1 [(170,280)])
        (.cut 291 ⟨850439,0,0,660065⟩
          (.tip 1 [(170,280)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 []))
    (.tip 1 [])
    (.tip 1 []))

private theorem block78Checked :
    decision ⟨851074,659126,677767,660389⟩ block78 = true := by
  decide +kernel

private def block79 : Branch :=
  (.cut 492 ⟨849911,0,677768,0⟩ block77 (.tip 1 []) block78 (.tip 1 []))

private theorem block79Checked :
    decision ⟨851074,659126,681275,660389⟩ block79 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block77Checked)
    (Or.inl rfl)
    (Or.inr block78Checked)
    (Or.inl rfl)

private def block80 : Branch :=
  (.cut 279 ⟨848241,0,0,660390⟩ block74 (.tip 1 []) (.tip 1 []) block79)

private theorem block80Checked :
    decision ⟨851074,659126,681275,661034⟩ block80 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block74Checked)
    (Or.inl rfl)
    (Or.inl rfl)
    (Or.inr block79Checked)

private def block81 : Branch :=
  (.cut 366 ⟨847406,0,681276,0⟩ block73 (.tip 1 []) block80 (.tip 1 []))

private theorem block81Checked :
    decision ⟨851074,659126,684633,661034⟩ block81 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block73Checked)
    (Or.inl rfl)
    (Or.inr block80Checked)
    (Or.inl rfl)

private def block82 : Branch :=
  (.cut 212 ⟨848023,659127,0,0⟩ block72 block81 (.tip 1 []) (.tip 1 []))

private theorem block82Checked :
    decision ⟨851074,660837,684633,661034⟩ block82 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block72Checked)
    (Or.inr block81Checked)
    (Or.inl rfl)
    (Or.inl rfl)

private def block83 : Branch :=
  (.cut 271 ⟨844612,0,0,661035⟩ block71 (.tip 1 []) (.tip 1 []) block82)

private theorem block83Checked :
    decision ⟨851074,660837,684633,662889⟩ block83 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block71Checked)
    (Or.inl rfl)
    (Or.inl rfl)
    (Or.inr block82Checked)

private def block84 : Branch :=
  (.cut 206 ⟨845296,660838,0,0⟩ block70 block83 (.tip 1 []) (.tip 1 []))

private theorem block84Checked :
    decision ⟨851074,664782,684633,662889⟩ block84 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block70Checked)
    (Or.inr block83Checked)
    (Or.inl rfl)
    (Or.inl rfl)

private def block85 : Branch :=
  (.cut 357 ⟨841855,0,684634,0⟩ block69 (.tip 1 []) block84 (.tip 1 []))

private theorem block85Checked :
    decision ⟨851074,664782,693885,662889⟩ block85 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block69Checked)
    (Or.inl rfl)
    (Or.inr block84Checked)
    (Or.inl rfl)

private def block86 : Branch :=
  (.cut 361 ⟨844612,0,682755,0⟩
    (.cut 356 ⟨841273,0,685094,0⟩
      (.tip 1 [(155,258),(72,24)])
      (.tip 1 [])
      (.tip 1 [(155,43),(72,357)])
      (.tip 1 []))
    (.tip 1 [])
    (.cut 277 ⟨847747,0,0,660470⟩
      (.cut 273 ⟨845930,0,0,660785⟩
        (.tip 1 [(155,42),(72,362)])
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(155,274),(72,362)]))
      (.tip 1 [])
      (.tip 1 [])
      (.cut 493 ⟨850439,0,676743,0⟩
        (.cut 491 ⟨849506,0,678667,0⟩
          (.cut 487 ⟨848826,0,680530,0⟩
            (.tip 1 [(155,278),(72,30)])
            (.tip 1 [])
            (.tip 1 [(155,278),(72,488)])
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 [(155,278),(72,492)])
          (.tip 1 []))
        (.tip 1 [])
        (.cut 495 ⟨851779,0,674633,0⟩
          (.cut 292 ⟨851075,0,0,659980⟩
            (.cut 291 ⟨850439,0,0,660065⟩
              (.tip 1 [(170,278)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 [])
            (.cut 494 ⟨851075,0,675670,0⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [])))
          (.tip 1 [])
          (.cut 293 ⟨851779,0,0,659890⟩
            (.cut 292 ⟨851075,0,0,659980⟩
              (.tip 1 [(170,278)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 [])
            (.cut 227 ⟨851779,657063,0,0⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [])))
          (.tip 1 []))
        (.tip 1 [])))
    (.tip 1 []))

private theorem block86Checked :
    decision ⟨852497,657424,693885,662889⟩ block86 = true := by
  decide +kernel

private def block87 : Branch :=
  (.cut 289 ⟨849506,0,0,660197⟩
    (.tip 1 [(170,41)])
    (.tip 1 [])
    (.tip 1 [])
    (.tip 1 [(170,290)]))

private theorem block87Checked :
    decision ⟨851778,657424,673698,662889⟩ block87 = true := by
  decide +kernel

private def block88 : Branch :=
  (.cut 230 ⟨853779,656092,0,0⟩
    (.cut 228 ⟨852498,656704,0,0⟩
      (.cut 227 ⟨851779,657063,0,0⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 []))
      (.cut 229 ⟨853178,656374,0,0⟩
        (.cut 294 ⟨852498,0,0,659804⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 []))
        (.cut 295 ⟨853178,0,0,659727⟩
          (.tip 1 [(170,294)])
          (.tip 1 [])
          (.tip 1 [])
          (.cut 497 ⟨853178,0,672910,0⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(72,26)])
            (.tip 1 [])))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 []))
    (.cut 499 ⟨854280,0,671785,0⟩
      (.cut 498 ⟨853779,0,672275,0⟩
        (.tip 1 [(155,294),(72,26)])
        (.tip 1 [])
        (.cut 296 ⟨853779,0,0,659663⟩
          (.tip 1 [(170,294)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 [])
      (.cut 466 ⟨854755,655453,0,0⟩
        (.cut 465 ⟨854280,655775,0,0⟩
          (.cut 296 ⟨853779,0,0,659663⟩
            (.tip 1 [(170,294)])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 []))
          (.cut 297 ⟨854280,0,0,659613⟩
            (.tip 1 [(170,294)])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 []))
        (.cut 298 ⟨854755,0,0,659567⟩
          (.tip 1 [(170,294)])
          (.tip 1 [])
          (.tip 1 [])
          (.cut 500 ⟨854755,0,671350,0⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [])))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 []))
    (.tip 1 [])
    (.tip 1 []))

private theorem block88Checked :
    decision ⟨855212,657424,673698,659889⟩ block88 = true := by
  decide +kernel

private def block89 : Branch :=
  (.cut 479 ⟨856359,0,667851,0⟩
    (.cut 478 ⟨855647,0,669577,0⟩
      (.cut 500 ⟨854755,0,671350,0⟩
        (.cut 499 ⟨854280,0,671785,0⟩
          (.tip 1 [(155,294),(72,26)])
          (.tip 1 [])
          (.tip 1 [(170,294)])
          (.tip 1 []))
        (.tip 1 [])
        (.cut 299 ⟨855213,0,0,659525⟩
          (.tip 1 [(170,294)])
          (.tip 1 [])
          (.tip 1 [])
          (.cut 477 ⟨855213,0,670934,0⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [])))
        (.tip 1 []))
      (.tip 1 [])
      (.cut 300 ⟨855647,0,0,659487⟩
        (.tip 1 [(170,294)])
        (.tip 1 [])
        (.tip 1 [])
        (.cut 468 ⟨855647,654865,0,0⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [])))
      (.tip 1 []))
    (.tip 1 [])
    (.cut 470 ⟨857355,653794,0,0⟩
      (.cut 469 ⟨856359,654410,0,0⟩
        (.cut 300 ⟨855647,0,0,659487⟩
          (.tip 1 [(170,294)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(202,468)]))
        (.cut 301 ⟨856359,0,0,659429⟩
          (.tip 1 [(170,294)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))
      (.cut 480 ⟨857355,0,665983,0⟩
        (.tip 1 [(170,294)])
        (.tip 1 [])
        (.cut 302 ⟨857355,0,0,659356⟩
          (.tip 1 [(170,294)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 []))

private theorem block89Checked :
    decision ⟨858549,655148,673698,659889⟩ block89 = true := by
  decide +kernel

private def block90 : Branch :=
  (.cut 467 ⟨855213,655149,0,0⟩ block88 block89 (.tip 1 []) (.tip 1 []))

private theorem block90Checked :
    decision ⟨858549,657424,673698,659889⟩ block90 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block88Checked)
    (Or.inr block89Checked)
    (Or.inl rfl)
    (Or.inl rfl)

private def block91 : Branch :=
  (.cut 482 ⟨859795,0,662729,0⟩
    (.cut 480 ⟨857355,0,665983,0⟩
      (.cut 478 ⟨855647,0,669577,0⟩
        (.tip 1 [(155,294),(72,26)])
        (.tip 1 [])
        (.tip 1 [(155,294),(72,479)])
        (.tip 1 []))
      (.tip 1 [])
      (.cut 481 ⟨858550,0,664219,0⟩
        (.tip 1 [(170,294)])
        (.tip 1 [])
        (.cut 303 ⟨858550,0,0,659282⟩
          (.tip 1 [(170,294)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 []))
    (.tip 1 [])
    (.cut 473 ⟨860940,651768,0,0⟩
      (.cut 472 ⟨859795,652383,0,0⟩
        (.tip 1 [(170,294)])
        (.cut 304 ⟨859795,0,0,659219⟩
          (.tip 1 [(170,294)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))
      (.cut 305 ⟨860940,0,0,659174⟩
        (.tip 1 [(170,294)])
        (.tip 1 [])
        (.tip 1 [])
        (.cut 484 ⟨861886,0,660759,0⟩
          (.cut 483 ⟨860940,0,661581,0⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])
          (.cut 475 ⟨862600,650926,0,0⟩
            (.cut 474 ⟨861886,651281,0,0⟩
              (.tip 1 [])
              (.tip 1 [(155,306),(72,27)])
              (.tip 1 [])
              (.tip 1 []))
            (.cut 445 ⟨863566,649980,0,0⟩
              (.cut 476 ⟨863193,650639,0,0⟩
                (.tip 1 [(155,306),(72,27)])
                (.cut 27 ⟨862950,0,659568,0⟩
                  (.tip 1 [(155,306),(72,27)])
                  (.tip 1 [])
                  (.cut 307 ⟨863193,0,0,659125⟩
                    (.tip 1 [(155,306),(72,27)])
                    (.tip 1 [])
                    (.tip 1 [])
                    (.tip 1 [(72,27)]))
                  (.tip 1 []))
                (.tip 1 [])
                (.tip 1 []))
              (.cut 485 ⟨863566,0,659526,0⟩
                (.tip 1 [(155,306),(72,27)])
                (.tip 1 [])
                (.cut 308 ⟨863566,0,0,659121⟩
                  (.tip 1 [(170,306)])
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 []))
                (.tip 1 []))
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])))
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 []))

private theorem block91Checked :
    decision ⟨864167,653085,673698,659889⟩ block91 = true := by
  decide +kernel

private def block92 : Branch :=
  (.cut 471 ⟨858550,653086,0,0⟩ block90 block91 (.tip 1 []) (.tip 1 []))

private theorem block92Checked :
    decision ⟨864167,657424,673698,659889⟩ block92 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block90Checked)
    (Or.inr block91Checked)
    (Or.inl rfl)
    (Or.inl rfl)

private def block93 : Branch :=
  (.cut 293 ⟨851779,0,0,659890⟩ block87 (.tip 1 []) (.tip 1 []) block92)

private theorem block93Checked :
    decision ⟨864167,657424,673698,662889⟩ block93 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block87Checked)
    (Or.inl rfl)
    (Or.inl rfl)
    (Or.inr block92Checked)

private def block94 : Branch :=
  (.cut 27 ⟨862950,0,659568,0⟩
    (.cut 482 ⟨859795,0,662729,0⟩
      (.tip 1 [(155,39),(72,32)])
      (.tip 1 [])
      (.tip 1 [(155,38),(72,27)])
      (.tip 1 []))
    (.tip 1 [])
    (.cut 309 ⟨864168,0,0,659118⟩
      (.tip 1 [(155,38),(72,27)])
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(72,34)]))
    (.tip 1 []))

private theorem block94Checked :
    decision ⟨867523,646346,673698,662889⟩ block94 = true := by
  decide +kernel

private def block95 : Branch :=
  (.cut 446 ⟨864168,646347,0,0⟩ block93 block94 (.tip 1 []) (.tip 1 []))

private theorem block95Checked :
    decision ⟨867523,657424,673698,662889⟩ block95 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block93Checked)
    (Or.inr block94Checked)
    (Or.inl rfl)
    (Or.inl rfl)

private def block96 : Branch :=
  (.cut 496 ⟨852498,0,673699,0⟩ block86 (.tip 1 []) block95 (.tip 1 []))

private theorem block96Checked :
    decision ⟨867523,657424,693885,662889⟩ block96 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block86Checked)
    (Or.inl rfl)
    (Or.inr block95Checked)
    (Or.inl rfl)

private def block97 : Branch :=
  (.cut 226 ⟨851075,657425,0,0⟩ block85 block96 (.tip 1 []) (.tip 1 []))

private theorem block97Checked :
    decision ⟨867523,664782,693885,662889⟩ block97 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block85Checked)
    (Or.inr block96Checked)
    (Or.inl rfl)
    (Or.inl rfl)

private def block98 : Branch :=
  (.cut 34 ⟨866468,0,656262,0⟩
    (.cut 480 ⟨857355,0,665983,0⟩
      (.tip 1 [(155,40),(72,24)])
      (.tip 1 [])
      (.tip 1 [(155,38),(72,34)])
      (.tip 1 []))
    (.tip 1 [])
    (.cut 448 ⟨878566,616962,0,0⟩
      (.tip 1 [(170,48),(57,28)])
      (.tip 1 [(170,48),(57,28)])
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 []))

private theorem block98Checked :
    decision ⟨886857,634966,693885,662889⟩ block98 = true := by
  decide +kernel

private def block99 : Branch :=
  (.cut 447 ⟨867524,634967,0,0⟩ block97 block98 (.tip 1 []) (.tip 1 []))

private theorem block99Checked :
    decision ⟨886857,664782,693885,662889⟩ block99 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block97Checked)
    (Or.inr block98Checked)
    (Or.inl rfl)
    (Or.inl rfl)

private def block100 : Branch :=
  (.cut 257 ⟨836803,0,0,662890⟩ block68 (.tip 1 []) (.tip 1 []) block99)

private theorem block100Checked :
    decision ⟨886857,664782,693885,683870⟩ block100 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block68Checked)
    (Or.inl rfl)
    (Or.inl rfl)
    (Or.inr block99Checked)

private def block101 : Branch :=
  (.cut 35 ⟨825008,0,693886,0⟩ block67 (.tip 1 []) block100 (.tip 1 []))

private theorem block101Checked :
    decision ⟨886857,664782,743221,683870⟩ block101 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block67Checked)
    (Or.inl rfl)
    (Or.inr block100Checked)
    (Or.inl rfl)

private def block102 : Branch :=
  (.cut 197 ⟨839955,664783,0,0⟩ block66 block101 (.tip 1 []) (.tip 1 []))

private theorem block102Checked :
    decision ⟨886857,710848,743221,683870⟩ block102 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block66Checked)
    (Or.inr block101Checked)
    (Or.inl rfl)
    (Or.inl rfl)

private def block103 : Branch :=
  (.cut 21 ⟨913912,0,601589,0⟩
    (.cut 25 ⟨879465,0,634619,0⟩
      (.tip 1 [(170,46),(57,32)])
      (.tip 1 [])
      (.tip 1 [(170,49),(57,33)])
      (.tip 1 []))
    (.tip 1 [])
    (.cut 5 ⟨941765,544571,0,0⟩
      (.cut 49 ⟨918243,0,0,652462⟩
        (.tip 1 [(170,49),(57,21)])
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(170,17),(57,15)]))
      (.cut 103 ⟨961831,0,0,632904⟩
        (.tip 1 [(170,103),(57,15)])
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(170,52),(57,18)]))
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 []))

private theorem block103Checked :
    decision ⟨999999,592087,743221,683870⟩ block103 = true := by
  decide +kernel

private def block104 : Branch :=
  (.cut 47 ⟨886858,592088,0,0⟩ block102 block103 (.tip 1 []) (.tip 1 []))

private theorem block104Checked :
    decision ⟨999999,710848,743221,683870⟩ block104 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block102Checked)
    (Or.inr block103Checked)
    (Or.inl rfl)
    (Or.inl rfl)

private def block105 : Branch :=
  (.cut 152 ⟨747613,0,743222,0⟩ block23 (.tip 1 []) block104 (.tip 1 []))

private theorem block105Checked :
    decision ⟨999999,710848,999999,683870⟩ block105 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block23Checked)
    (Or.inl rfl)
    (Or.inr block104Checked)
    (Or.inl rfl)

private def block106 : Branch :=
  (.cut 109 ⟨735475,0,0,683871⟩ block22 (.tip 1 []) (.tip 1 []) block105)

private theorem block106Checked :
    decision ⟨999999,710848,999999,999999⟩ block106 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block22Checked)
    (Or.inl rfl)
    (Or.inl rfl)
    (Or.inr block105Checked)

private def block107 : Branch :=
  (.cut 162 ⟨673417,710849,0,0⟩ block21 block106 (.tip 1 []) (.tip 1 []))

private theorem block107Checked :
    decision ⟨999999,999999,999999,999999⟩ block107 = true :=
  joinChecked (by decide +kernel)
    (Or.inr block21Checked)
    (Or.inr block106Checked)
    (Or.inl rfl)
    (Or.inl rfl)

theorem upper {x : Quad} (hv : ProductTree.Valid table x)
    (hx : x.LE ⟨999999,999999,999999,999999⟩) :
    Quad.dot ⟨227,202,72,170⟩ x < 486998000 ∨
    Quad.dot ⟨199,141,55,128⟩ x < 379999293 := by
  by_contra! h
  apply ProductTree.soundAny hv hx block107Checked
  simp only [lower, List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨h.1,h.2,fun _ => trivial⟩

end Erdos699.Peaks.Eight.Ord0162
