module

public import Erdos699.EightClips1430Rows

/-!
# A weighted bound for the assignment 1, 4, 3, 0 at primes 2, 3, 5, 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Clips.For1430
open Nine

set_option maxHeartbeats 14000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

def weights : Quad := ⟨76,38,52,89⟩

def done (u : Quad) : Bool := decide (
  weights.dot u ≤ 185999100 ∨
  1020*weights.dot u + 646*149994000 ≤ 1020*185999100 +
    646*(51*u.a + 60*u.b + 30*u.c + 60*u.d) ∨
  1020*weights.dot u + 646*149994000 ≤ 1020*185999100 +
    646*(30*u.a + 60*u.b + 51*u.c + 60*u.d))

private theorem finish {x u : Quad} (hw : Grid.LastSix.Result x) (hu : x.LE u)
    (h : done u = true) : weights.dot x ≤ 185999100 := by
  obtain ⟨ha,hb,hc,hd⟩ := hu
  obtain ⟨he,hf⟩ := hw
  unfold done at h
  have hv := of_decide_eq_true h
  simp only [weights,Quad.dot] at hv ⊢
  rcases hv with h1|h2|h3 <;> omega

private def proof : Tree :=
  (.split 0 ⟨732461,0,0,685400⟩
    (.split 1 ⟨0,0,624640,755278⟩ .leaf .leaf
      (.split 2 ⟨0,0,463060,889617⟩ .leaf .leaf
        (.split 3 ⟨629294,0,0,883359⟩
          (.split 4 ⟨0,898327,0,835330⟩ .leaf
            (.split 5 ⟨0,0,388770,941476⟩ .leaf .leaf
              (.split 6 ⟨559949,0,0,967469⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf .leaf) .leaf .leaf
          (.split 7 ⟨673060,711203,0,0⟩ .leaf .leaf .leaf .leaf))
        (.split 7 ⟨673060,711203,0,0⟩
          (.split 8 ⟨0,892139,455482,0⟩ .leaf
            (.split 9 ⟨0,0,583580,811766⟩ .leaf .leaf
              (.split 10 ⟨613030,777386,0,838161⟩
                (.split 11 ⟨0,827952,538898,0⟩ .leaf
                  (.split 12 ⟨0,0,546066,859082⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
                (.split 12 ⟨0,0,546066,859082⟩ .leaf .leaf
                  (.split 3 ⟨629294,0,0,883359⟩ .leaf .leaf .leaf
                    (.split 13 ⟨591417,749962,0,859564⟩ .leaf
                      (.split 14 ⟨0,0,536070,871366⟩ .leaf .leaf (.tip 15 38) .leaf) .leaf .leaf))
                  (.split 16 ⟨0,0,575038,829426⟩ .leaf .leaf
                    (.split 17 ⟨0,0,558960,849466⟩ .leaf .leaf (.tip 18 38) (.tip 19 52)) .leaf)) .leaf
                (.split 11 ⟨0,827952,538898,0⟩ .leaf
                  (.split 20 ⟨633866,803788,0,808050⟩ .leaf
                    (.split 21 ⟨0,0,579071,820876⟩ .leaf .leaf (.tip 22 38) .leaf) .leaf .leaf) .leaf .leaf))
              (.split 11 ⟨0,827952,538898,0⟩ .leaf
                (.split 23 ⟨0,0,596897,787366⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)) .leaf .leaf)
          (.split 9 ⟨0,0,583580,811766⟩ .leaf .leaf
            (.split 24 ⟨716184,0,0,831155⟩
              (.split 12 ⟨0,0,546066,859082⟩ .leaf .leaf
                (.split 25 ⟨630106,0,0,883254⟩ .leaf .leaf .leaf
                  (.split 26 ⟨701092,0,0,864477⟩
                    (.split 14 ⟨0,0,536070,871366⟩ .leaf .leaf
                      (.split 27 ⟨0,0,531477,876516⟩ .leaf .leaf
                        (.split 26 ⟨700268,0,0,865300⟩
                          (.split 28 ⟨697206,0,0,879890⟩
                            (.split 29 ⟨630336,0,0,883167⟩ .leaf .leaf .leaf
                              (.split 30 ⟨674016,710812,0,0⟩ .leaf
                                (.split 29 ⟨630379,0,0,883123⟩ .leaf .leaf .leaf
                                  (.split 28 ⟨695675,0,0,881421⟩
                                    (.split 30 ⟨674212,710617,0,0⟩ .leaf (.tip 28 76) .leaf .leaf) .leaf .leaf (.tip 28 76))) .leaf .leaf)) .leaf .leaf (.tip 28 76)) .leaf .leaf .leaf)
                        (.split 26 ⟨700268,0,0,865300⟩
                          (.split 26 ⟨699856,0,0,865712⟩
                            (.split 30 ⟨674016,710812,0,0⟩ .leaf
                              (.split 26 ⟨699650,0,0,865918⟩
                                (.split 30 ⟨674212,710617,0,0⟩ .leaf
                                  (.split 14 ⟨0,0,535729,871707⟩ .leaf .leaf
                                    (.split 26 ⟨699547,0,0,866021⟩
                                      (.split 30 ⟨674309,710519,0,0⟩ .leaf
                                        (.split 31 ⟨0,0,532606,876172⟩ .leaf .leaf .leaf (.tip 14 52)) .leaf .leaf) .leaf .leaf .leaf) .leaf) .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))
                      (.split 32 ⟨0,0,539368,869610⟩ .leaf .leaf .leaf (.tip 26 76))) .leaf .leaf
                    (.split 33 ⟨711293,0,0,845803⟩
                      (.split 34 ⟨708647,0,0,858231⟩
                        (.split 30 ⟨674016,710812,0,0⟩ .leaf
                          (.split 26 ⟨701915,0,0,863653⟩ .leaf .leaf .leaf
                            (.split 30 ⟨674212,710617,0,0⟩ .leaf
                              (.split 26 ⟨702327,0,0,863241⟩ .leaf .leaf .leaf
                                (.split 12 ⟨0,0,545378,859769⟩ .leaf .leaf (.tip 35 76) .leaf)) .leaf .leaf)) .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)))
                (.split 16 ⟨0,0,575038,829426⟩ .leaf .leaf
                  (.split 17 ⟨0,0,558960,849466⟩ .leaf .leaf
                    (.split 33 ⟨711293,0,0,845803⟩
                      (.split 36 ⟨0,0,552566,856340⟩ .leaf .leaf
                        (.split 33 ⟨710526,0,0,846569⟩
                          (.split 30 ⟨674016,710812,0,0⟩ .leaf
                            (.split 33 ⟨710143,0,0,846953⟩
                              (.split 30 ⟨674212,710617,0,0⟩ .leaf
                                (.split 12 ⟨0,0,546753,858394⟩ .leaf .leaf .leaf (.tip 36 52)) .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf .leaf)
                        (.split 33 ⟨710526,0,0,846569⟩
                          (.split 30 ⟨674016,710812,0,0⟩ .leaf
                            (.split 36 ⟨0,0,553937,854969⟩ .leaf .leaf (.tip 36 52)
                              (.split 33 ⟨710143,0,0,846953⟩
                                (.split 30 ⟨674212,710617,0,0⟩ .leaf
                                  (.split 17 ⟨0,0,558221,850205⟩ .leaf .leaf
                                    (.split 36 ⟨0,0,554622,854283⟩ .leaf .leaf .leaf (.tip 17 52)) .leaf) .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf)
                    (.split 37 ⟨0,0,571458,841542⟩ .leaf .leaf
                      (.split 33 ⟨711293,0,0,845803⟩
                        (.split 19 ⟨0,0,567042,846411⟩ .leaf .leaf
                          (.split 30 ⟨674016,710812,0,0⟩ .leaf (.tip 19 52) .leaf .leaf) (.tip 19 52)) .leaf .leaf
                        (.split 38 ⟨715095,0,0,835056⟩
                          (.split 30 ⟨674016,710812,0,0⟩ .leaf
                            (.split 38 ⟨714551,0,0,835601⟩
                              (.split 30 ⟨674212,710617,0,0⟩ .leaf
                                (.split 38 ⟨714279,0,0,835873⟩
                                  (.split 19 ⟨0,0,568874,844580⟩ .leaf .leaf
                                    (.split 39 ⟨707586,709919,0,0⟩ .leaf
                                      (.split 33 ⟨712059,0,0,845036⟩ .leaf .leaf .leaf (.tip 33 76)) .leaf .leaf)
                                    (.split 39 ⟨707586,709919,0,0⟩ .leaf
                                      (.split 38 ⟨714143,0,0,836009⟩
                                        (.split 19 ⟨0,0,569485,843968⟩ .leaf .leaf
                                          (.split 38 ⟨714075,0,0,836077⟩ (.tip 19 52) .leaf .leaf .leaf)
                                          (.split 37 ⟨0,0,571021,841978⟩ .leaf .leaf
                                            (.split 38 ⟨714075,0,0,836077⟩
                                              (.split 38 ⟨714041,0,0,836111⟩
                                                (.split 37 ⟨0,0,570803,842197⟩ .leaf .leaf
                                                  (.split 19 ⟨0,0,569791,843662⟩ .leaf .leaf .leaf (.tip 19 52)) .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf)) .leaf .leaf .leaf) .leaf .leaf)) .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf .leaf))
                      (.split 38 ⟨715095,0,0,835056⟩
                        (.split 30 ⟨674016,710812,0,0⟩ .leaf
                          (.split 16 ⟨0,0,574509,829955⟩ .leaf .leaf
                            (.split 30 ⟨674212,710617,0,0⟩ .leaf
                              (.split 38 ⟨714551,0,0,835601⟩
                                (.split 39 ⟨707586,709919,0,0⟩ .leaf
                                  (.split 16 ⟨0,0,574245,830220⟩ .leaf .leaf (.tip 37 52) .leaf) .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf) .leaf) .leaf .leaf) .leaf .leaf .leaf))) .leaf)) .leaf .leaf
              (.split 40 ⟨729090,0,0,698641⟩
                (.split 40 ⟨727404,0,0,700326⟩
                  (.split 40 ⟨726561,0,0,701169⟩
                    (.split 40 ⟨726140,0,0,701591⟩
                      (.split 21 ⟨0,0,579071,820876⟩ .leaf .leaf
                        (.split 40 ⟨725929,0,0,701801⟩
                          (.split 40 ⟨725824,0,0,701907⟩
                            (.split 39 ⟨707586,709919,0,0⟩ .leaf
                              (.split 40 ⟨725771,0,0,701959⟩
                                (.split 41 ⟨725508,0,0,812090⟩
                                  (.split 16 ⟨0,0,575038,829426⟩ .leaf .leaf .leaf (.tip 16 52)) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))
            (.split 23 ⟨0,0,596897,787366⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf))
      (.split 42 ⟨0,799502,587978,0⟩ .leaf
        (.split 43 ⟨0,0,813763,647274⟩ .leaf .leaf
          (.split 44 ⟨0,704095,725446,0⟩ .leaf
            (.split 45 ⟨0,0,762418,691315⟩ .leaf .leaf
              (.split 46 ⟨0,0,735100,731937⟩ .leaf .leaf
                (.split 47 ⟨0,0,707310,744840⟩ .leaf .leaf (.tip 40 76)
                  (.split 40 ⟨729090,0,0,698641⟩
                    (.split 40 ⟨727404,0,0,700326⟩
                      (.split 40 ⟨726561,0,0,701169⟩
                        (.split 48 ⟨0,0,718081,742314⟩ .leaf .leaf .leaf
                          (.split 40 ⟨726140,0,0,701591⟩
                            (.split 40 ⟨725929,0,0,701801⟩
                              (.split 49 ⟨0,0,732613,738966⟩ .leaf .leaf
                                (.split 40 ⟨725824,0,0,701907⟩ (.tip 50 38) .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf))
                (.split 51 ⟨0,0,753124,711376⟩ .leaf .leaf
                  (.split 40 ⟨729090,0,0,698641⟩
                    (.split 40 ⟨727404,0,0,700326⟩
                      (.split 40 ⟨726561,0,0,701169⟩
                        (.split 52 ⟨0,0,745113,728343⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf)) (.tip 53 38))
            (.split 7 ⟨673060,711203,0,0⟩ (.tip 54 38)
              (.split 40 ⟨729090,0,0,698641⟩
                (.split 47 ⟨0,0,707310,744840⟩ .leaf .leaf
                  (.split 40 ⟨727404,0,0,700326⟩
                    (.split 55 ⟨0,0,630728,753705⟩ .leaf .leaf .leaf
                      (.split 40 ⟨726561,0,0,701169⟩ (.tip 56 52) .leaf .leaf .leaf)) .leaf .leaf .leaf)
                  (.split 40 ⟨727404,0,0,700326⟩
                    (.split 40 ⟨726561,0,0,701169⟩
                      (.split 40 ⟨726140,0,0,701591⟩
                        (.split 48 ⟨0,0,718081,742314⟩ .leaf .leaf .leaf (.tip 50 38)) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf) .leaf .leaf) .leaf)
          (.split 57 ⟨0,593221,862589,0⟩ .leaf
            (.split 58 ⟨644150,0,881460,0⟩ .leaf .leaf .leaf .leaf)
            (.split 44 ⟨0,704095,725446,0⟩ .leaf .leaf .leaf .leaf) .leaf)) .leaf .leaf)) .leaf .leaf
    (.split 7 ⟨673060,711203,0,0⟩
      (.split 42 ⟨0,799502,587978,0⟩ .leaf
        (.split 57 ⟨0,593221,862589,0⟩ .leaf (.tip 59 52) .leaf .leaf) .leaf .leaf)
      (.split 60 ⟨747013,0,743362,0⟩
        (.split 58 ⟨644150,0,881460,0⟩
          (.split 61 ⟨0,0,918483,597827⟩ .leaf .leaf .leaf .leaf) .leaf
          (.split 43 ⟨0,0,813763,647274⟩ .leaf .leaf
            (.split 62 ⟨0,682613,762770,0⟩ .leaf (.tip 63 76) .leaf .leaf)
            (.split 64 ⟨709470,0,814641,0⟩ .leaf .leaf .leaf .leaf)) .leaf) .leaf
        (.split 65 ⟨885113,0,639952,0⟩
          (.split 66 ⟨818175,0,705592,0⟩
            (.split 67 ⟨798545,0,715144,0⟩
              (.split 68 ⟨750366,610001,0,677302⟩ .leaf .leaf .leaf
                (.split 69 ⟨760731,0,740471,0⟩ .leaf .leaf
                  (.split 39 ⟨707586,709919,0,0⟩ .leaf
                    (.split 70 ⟨789006,610001,724177,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf)) .leaf
              (.split 40 ⟨746258,0,0,681473⟩ .leaf .leaf .leaf
                (.split 40 ⟨748221,0,0,679509⟩ .leaf .leaf .leaf
                  (.split 71 ⟨792666,704890,0,0⟩ .leaf
                    (.split 40 ⟨749203,0,0,678527⟩ .leaf .leaf .leaf
                      (.split 40 ⟨749694,0,0,678036⟩ .leaf .leaf .leaf
                        (.split 72 ⟨801426,610001,708668,0⟩ .leaf .leaf
                          (.split 68 ⟨750366,610001,0,677302⟩ .leaf .leaf .leaf
                            (.split 73 ⟨810216,610001,702030,0⟩ .leaf .leaf .leaf .leaf)) .leaf))) .leaf .leaf))) .leaf) .leaf
            (.split 74 ⟨835236,678831,0,0⟩
              (.split 40 ⟨746258,0,0,681473⟩ .leaf .leaf .leaf
                (.split 40 ⟨748221,0,0,679509⟩ .leaf .leaf .leaf
                  (.split 71 ⟨792666,704890,0,0⟩ .leaf
                    (.split 40 ⟨749203,0,0,678527⟩ .leaf .leaf .leaf
                      (.split 75 ⟨825066,691394,0,0⟩
                        (.split 40 ⟨749694,0,0,678036⟩ .leaf .leaf .leaf
                          (.split 68 ⟨750366,610001,0,677302⟩ .leaf .leaf .leaf
                            (.split 76 ⟨810396,610001,701964,0⟩ .leaf .leaf
                              (.split 77 ⟨820056,699496,0,0⟩ .leaf
                                (.split 78 ⟨819366,610001,697466,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf)))
                        (.split 40 ⟨749694,0,0,678036⟩ .leaf .leaf .leaf
                          (.split 78 ⟨819366,610001,697466,0⟩ .leaf .leaf
                            (.split 40 ⟨749940,0,0,677791⟩ .leaf .leaf .leaf
                              (.split 68 ⟨750366,610001,0,677302⟩ .leaf .leaf .leaf
                                (.split 79 ⟨831786,610001,690752,0⟩ (.tip 80 38) .leaf .leaf .leaf))) .leaf)) .leaf .leaf)) .leaf .leaf)))
              (.split 40 ⟨746258,0,0,681473⟩ .leaf .leaf .leaf
                (.split 81 ⟨864840,0,662969,0⟩
                  (.split 40 ⟨748221,0,0,679509⟩ .leaf .leaf .leaf
                    (.split 82 ⟨842188,0,689634,0⟩
                      (.split 40 ⟨749203,0,0,678527⟩ .leaf .leaf .leaf
                        (.split 78 ⟨819366,610001,697466,0⟩ .leaf .leaf
                          (.split 40 ⟨749694,0,0,678036⟩ .leaf .leaf .leaf
                            (.split 40 ⟨749940,0,0,677791⟩ .leaf .leaf .leaf
                              (.split 79 ⟨831786,610001,690752,0⟩ .leaf .leaf (.tip 83 76) .leaf))) .leaf)) .leaf
                      (.split 40 ⟨749203,0,0,678527⟩ .leaf .leaf .leaf
                        (.split 84 ⟨846109,0,0,675431⟩ (.tip 85 76) .leaf .leaf
                          (.split 86 ⟨859807,0,674033,0⟩
                            (.split 87 ⟨851106,610001,681732,0⟩
                              (.split 88 ⟨842616,676192,0,0⟩ .leaf
                                (.split 82 ⟨843691,0,688131,0⟩ .leaf .leaf
                                  (.split 89 ⟨846382,0,0,674188⟩ .leaf .leaf .leaf
                                    (.split 82 ⟨844443,0,687380,0⟩ .leaf .leaf (.tip 84 76) .leaf)) .leaf) .leaf .leaf) .leaf
                              (.split 88 ⟨842616,676192,0,0⟩ .leaf
                                (.split 84 ⟨847657,0,0,673883⟩ .leaf .leaf .leaf
                                  (.split 84 ⟨848431,0,0,673109⟩ .leaf .leaf .leaf
                                    (.split 86 ⟨858466,0,675375,0⟩
                                      (.split 84 ⟨848818,0,0,672722⟩ .leaf .leaf .leaf
                                        (.split 86 ⟨857795,0,676045,0⟩
                                          (.split 84 ⟨849012,0,0,672529⟩ .leaf .leaf .leaf
                                            (.split 90 ⟨852547,675560,0,0⟩ .leaf
                                              (.split 86 ⟨857460,0,676381,0⟩
                                                (.split 84 ⟨849108,0,0,672432⟩ .leaf .leaf .leaf
                                                  (.split 91 ⟨854533,674968,0,0⟩ .leaf
                                                    (.split 92 ⟨852066,610001,681373,0⟩ .leaf .leaf
                                                      (.split 86 ⟨857292,0,676548,0⟩
                                                        (.split 93 ⟨856246,0,0,672053⟩ (.tip 94 76) .leaf .leaf
                                                          (.split 95 ⟨855436,674529,0,0⟩ .leaf (.tip 96 76) .leaf .leaf)) .leaf .leaf .leaf) .leaf) .leaf .leaf)) .leaf .leaf .leaf) .leaf .leaf)) .leaf .leaf .leaf)) .leaf (.tip 97 76) .leaf))) .leaf .leaf) .leaf) .leaf
                            (.split 84 ⟨847657,0,0,673883⟩ .leaf .leaf .leaf
                              (.split 88 ⟨842616,676192,0,0⟩ .leaf
                                (.split 84 ⟨848431,0,0,673109⟩ .leaf .leaf .leaf
                                  (.split 97 ⟨856580,0,0,672232⟩ .leaf .leaf .leaf
                                    (.split 81 ⟨863939,0,663869,0⟩
                                      (.split 98 ⟨855318,675024,0,0⟩ .leaf
                                        (.split 97 ⟨857018,0,0,671793⟩ .leaf .leaf .leaf
                                          (.split 81 ⟨863489,0,664320,0⟩ (.tip 86 52) .leaf .leaf .leaf)) .leaf .leaf) .leaf .leaf .leaf))) .leaf .leaf)) .leaf))) .leaf)) .leaf
                  (.split 40 ⟨748221,0,0,679509⟩ .leaf .leaf .leaf
                    (.split 99 ⟨875683,0,0,660740⟩
                      (.split 40 ⟨749203,0,0,678527⟩ .leaf .leaf .leaf
                        (.split 84 ⟨846109,0,0,675431⟩ .leaf .leaf .leaf
                          (.split 84 ⟨847657,0,0,673883⟩ .leaf .leaf .leaf
                            (.split 100 ⟨865566,668943,0,0⟩ (.tip 97 76)
                              (.split 97 ⟨856193,0,0,672619⟩ .leaf .leaf .leaf
                                (.split 97 ⟨856825,0,0,671987⟩ .leaf .leaf .leaf (.tip 101 52))) .leaf .leaf)))) .leaf .leaf (.tip 101 52))) .leaf)) .leaf .leaf) .leaf) .leaf
          (.split 102 ⟨885727,592686,0,0⟩
            (.split 74 ⟨835236,678831,0,0⟩ .leaf
              (.split 40 ⟨746258,0,0,681473⟩ .leaf .leaf .leaf
                (.split 40 ⟨748221,0,0,679509⟩ .leaf .leaf .leaf
                  (.split 99 ⟨875683,0,0,660740⟩ (.tip 97 76) .leaf .leaf .leaf))) .leaf .leaf)
            (.split 99 ⟨875683,0,0,660740⟩ .leaf .leaf .leaf
              (.split 103 ⟨972733,0,0,598807⟩
                (.split 104 ⟨921447,0,0,646580⟩ .leaf .leaf .leaf
                  (.split 105 ⟨939511,545848,0,0⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf .leaf)) .leaf .leaf) .leaf) .leaf) .leaf .leaf))

private theorem checked :
    check rows weights 185999100 done proof ⟨1000000,1000000,1000000,1000000⟩ = true := by
  decide +kernel

theorem upper {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    weights.dot (levels n) ≤ 185999100 := by
  have hu := (Grid.initial hn hn14).point
  exact sound (valid hn hn14) (fun _ => finish (Grid.LastSix.both hn hn14)) hu checked

end Erdos699.Peaks.Eight.Clips.For1430
