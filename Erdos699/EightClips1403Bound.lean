module

public import Erdos699.EightClips1403Rows

/-!
# A weighted bound for the assignment 1, 4, 0, 3 at primes 2, 3, 5, 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Clips.For1403
open Nine

set_option maxHeartbeats 14000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

def weights : Quad := ⟨54,28,72,36⟩

def done (u : Quad) : Bool := decide (
  weights.dot u ≤ 138999100 ∨
  1020*weights.dot u + 476*149994000 ≤ 1020*138999100 +
    476*(51*u.a + 60*u.b + 30*u.c + 60*u.d) ∨
  1020*weights.dot u + 476*149994000 ≤ 1020*138999100 +
    476*(30*u.a + 60*u.b + 51*u.c + 60*u.d))

private theorem finish {x u : Quad} (hw : Grid.LastSix.Result x) (hu : x.LE u)
    (h : done u = true) : weights.dot x ≤ 138999100 := by
  obtain ⟨ha,hb,hc,hd⟩ := hu
  obtain ⟨he,hf⟩ := hw
  unfold done at h
  have hv := of_decide_eq_true h
  simp only [weights,Quad.dot] at hv ⊢
  rcases hv with h1|h2|h3 <;> omega

private def proof : Tree :=
  (.split 0 ⟨747013,0,743362,0⟩
    (.split 1 ⟨0,0,624640,755278⟩ .leaf .leaf .leaf
      (.split 2 ⟨0,801528,585220,0⟩ .leaf
        (.split 3 ⟨0,658183,775588,0⟩ .leaf
          (.split 4 ⟨0,0,839018,622879⟩ .leaf .leaf
            (.split 5 ⟨0,0,762418,691315⟩ .leaf .leaf
              (.split 6 ⟨732461,0,0,685400⟩
                (.split 7 ⟨0,0,735100,731937⟩ .leaf .leaf .leaf (.tip 8 36)) .leaf .leaf .leaf)
              (.split 9 ⟨718997,0,795021,0⟩
                (.split 10 ⟨0,0,813763,647274⟩ .leaf .leaf
                  (.split 11 ⟨0,0,790714,677440⟩ .leaf .leaf (.tip 12 36)
                    (.split 13 ⟨0,644967,799971,0⟩ .leaf
                      (.split 14 ⟨713446,0,807420,0⟩
                        (.split 15 ⟨0,0,792463,675776⟩ .leaf .leaf .leaf
                          (.split 13 ⟨0,643104,801834,0⟩ .leaf
                            (.split 15 ⟨0,0,793295,674944⟩ .leaf .leaf .leaf
                              (.split 16 ⟨0,0,813142,650689⟩ .leaf .leaf
                                (.split 14 ⟨710966,0,809900,0⟩
                                  (.split 15 ⟨0,0,793711,674528⟩ .leaf .leaf .leaf
                                    (.split 13 ⟨0,642173,802766,0⟩ .leaf
                                      (.split 16 ⟨0,0,812832,651000⟩ .leaf .leaf
                                        (.split 15 ⟨0,0,793919,674320⟩ .leaf .leaf .leaf
                                          (.split 16 ⟨0,0,812677,651155⟩ .leaf .leaf
                                            (.split 13 ⟨0,641707,803231,0⟩ .leaf
                                              (.split 14 ⟨709726,0,811140,0⟩
                                                (.split 15 ⟨0,0,794023,674216⟩ .leaf .leaf .leaf
                                                  (.split 16 ⟨0,0,812599,651232⟩ .leaf .leaf
                                                    (.split 13 ⟨0,641474,803464,0⟩ .leaf (.tip 14 54) .leaf .leaf) .leaf)) .leaf (.tip 14 54) .leaf) .leaf .leaf) .leaf)) .leaf) .leaf .leaf)) .leaf
                                  (.split 15 ⟨0,0,793711,674528⟩ .leaf .leaf .leaf (.tip 14 54)) .leaf) .leaf)) .leaf .leaf)) .leaf
                        (.split 15 ⟨0,0,792463,675776⟩ .leaf .leaf .leaf
                          (.split 17 ⟨717901,0,799430,0⟩
                            (.split 15 ⟨0,0,793295,674944⟩ .leaf .leaf .leaf
                              (.split 13 ⟨0,643104,801834,0⟩ .leaf (.tip 14 54) .leaf .leaf)) .leaf .leaf .leaf)) .leaf)
                      (.split 3 ⟨0,656017,777754,0⟩ .leaf
                        (.split 3 ⟨0,654934,778837,0⟩ .leaf
                          (.split 15 ⟨0,0,792463,675776⟩ .leaf .leaf .leaf (.tip 18 54)) .leaf .leaf) .leaf .leaf) .leaf))
                  (.split 13 ⟨0,644967,799971,0⟩ .leaf
                    (.split 19 ⟨709470,0,814641,0⟩
                      (.split 20 ⟨704036,0,824325,0⟩
                        (.split 4 ⟨0,0,836316,625580⟩ .leaf .leaf
                          (.split 13 ⟨0,643104,801834,0⟩ .leaf
                            (.split 4 ⟨0,0,834965,626931⟩ .leaf .leaf
                              (.split 13 ⟨0,642173,802766,0⟩ .leaf
                                (.split 21 ⟨0,0,831249,642019⟩ .leaf .leaf
                                  (.split 16 ⟨0,0,817684,646148⟩ .leaf .leaf .leaf (.tip 21 36))
                                  (.split 13 ⟨0,641707,803231,0⟩ .leaf
                                    (.split 22 ⟨703001,0,828031,0⟩
                                      (.split 4 ⟨0,0,834290,627607⟩ .leaf .leaf
                                        (.split 13 ⟨0,641474,803464,0⟩ .leaf (.tip 21 36) .leaf .leaf) .leaf) .leaf .leaf .leaf) .leaf .leaf)) .leaf .leaf) .leaf) .leaf .leaf) (.tip 22 54)) .leaf (.tip 13 28) .leaf) .leaf .leaf .leaf) .leaf .leaf)) .leaf
                (.split 23 ⟨734947,0,762016,0⟩
                  (.split 24 ⟨728321,0,776844,0⟩
                    (.split 25 ⟨0,0,783805,684416⟩ .leaf .leaf (.tip 24 54)
                      (.split 24 ⟨725946,0,779220,0⟩
                        (.split 11 ⟨0,0,790714,677440⟩ .leaf .leaf
                          (.split 3 ⟨0,656017,777754,0⟩ .leaf
                            (.split 24 ⟨724758,0,780407,0⟩ (.tip 15 36) .leaf .leaf .leaf) .leaf .leaf)
                          (.split 3 ⟨0,656017,777754,0⟩ .leaf
                            (.split 24 ⟨724758,0,780407,0⟩
                              (.split 3 ⟨0,654934,778837,0⟩ .leaf (.tip 15 36) .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf)) .leaf .leaf .leaf)) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf))
            (.split 26 ⟨644150,0,881460,0⟩
              (.split 27 ⟨0,593221,862589,0⟩ .leaf
                (.split 28 ⟨573889,0,960581,0⟩
                  (.split 29 ⟨0,0,918483,597827⟩ .leaf .leaf .leaf
                    (.split 30 ⟨0,552204,945713,0⟩ .leaf
                      (.split 31 ⟨0,0,990650,540821⟩ .leaf .leaf (.tip 32 54) .leaf) .leaf .leaf)) .leaf
                  (.split 33 ⟨609493,0,937546,0⟩
                    (.split 29 ⟨0,0,918483,597827⟩ .leaf .leaf .leaf
                      (.split 34 ⟨0,567217,925522,0⟩ .leaf
                        (.split 30 ⟨0,552204,945713,0⟩ .leaf (.tip 35 36) .leaf .leaf) .leaf .leaf)) .leaf
                    (.split 29 ⟨0,0,918483,597827⟩ .leaf .leaf
                      (.split 4 ⟨0,0,841719,620177⟩ .leaf .leaf .leaf
                        (.split 36 ⟨0,0,902023,613351⟩ .leaf .leaf .leaf
                          (.split 37 ⟨0,589467,898431,0⟩ .leaf
                            (.split 38 ⟨643430,0,883971,0⟩
                              (.split 37 ⟨0,587590,900308,0⟩ .leaf
                                (.split 39 ⟨0,0,909859,611085⟩ .leaf .leaf .leaf
                                  (.split 38 ⟨643070,0,884331,0⟩
                                    (.split 34 ⟨0,575969,916770,0⟩ .leaf .leaf
                                      (.split 37 ⟨0,586652,901247,0⟩ .leaf
                                        (.split 38 ⟨642890,0,884511,0⟩
                                          (.split 40 ⟨0,0,911581,609791⟩ .leaf .leaf .leaf
                                            (.split 34 ⟨0,576826,915914,0⟩ .leaf .leaf (.tip 41 36) .leaf)) .leaf .leaf .leaf) .leaf .leaf) .leaf) .leaf .leaf .leaf)) .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf)))
                      (.split 34 ⟨0,567217,925522,0⟩ .leaf
                        (.split 42 ⟨635634,0,920231,0⟩ (.tip 43 28) .leaf .leaf .leaf)
                        (.split 34 ⟨0,572450,920290,0⟩ .leaf .leaf (.tip 37 28) .leaf) .leaf)) .leaf) .leaf) .leaf .leaf) .leaf
              (.split 19 ⟨709470,0,814641,0⟩
                (.split 27 ⟨0,593221,862589,0⟩ .leaf
                  (.split 44 ⟨688089,0,857493,0⟩ (.tip 45 54) .leaf (.tip 46 54) .leaf)
                  (.split 13 ⟨0,644967,799971,0⟩ .leaf
                    (.split 20 ⟨704036,0,824325,0⟩
                      (.split 47 ⟨0,626349,852673,0⟩ .leaf
                        (.split 44 ⟨688793,0,856788,0⟩ (.tip 44 54) .leaf
                          (.split 48 ⟨701158,0,843136,0⟩
                            (.split 44 ⟨691694,0,853888,0⟩ (.tip 4 36) .leaf
                              (.split 4 ⟨0,0,841719,620177⟩ .leaf .leaf .leaf
                                (.split 44 ⟨693144,0,852438,0⟩ .leaf .leaf (.tip 49 54) .leaf)) .leaf) .leaf .leaf .leaf) .leaf)
                        (.split 13 ⟨0,643104,801834,0⟩ .leaf
                          (.split 48 ⟨701158,0,843136,0⟩
                            (.split 13 ⟨0,642173,802766,0⟩ .leaf
                              (.split 47 ⟨0,629707,849315,0⟩ .leaf
                                (.split 4 ⟨0,0,841719,620177⟩ .leaf .leaf .leaf
                                  (.split 4 ⟨0,0,843070,618826⟩ .leaf .leaf .leaf (.tip 49 54)))
                                (.split 4 ⟨0,0,841719,620177⟩ .leaf .leaf .leaf
                                  (.split 13 ⟨0,641707,803231,0⟩ .leaf
                                    (.split 47 ⟨0,631386,847636,0⟩ .leaf (.tip 4 36)
                                      (.split 13 ⟨0,641474,803464,0⟩ .leaf
                                        (.split 4 ⟨0,0,843070,618826⟩ .leaf .leaf .leaf
                                          (.split 47 ⟨0,632226,846797,0⟩ .leaf .leaf (.tip 50 54) .leaf)) .leaf .leaf) .leaf) .leaf .leaf)) .leaf) .leaf .leaf) .leaf
                            (.split 13 ⟨0,642173,802766,0⟩ .leaf (.tip 4 36) .leaf .leaf) .leaf) .leaf .leaf) .leaf) .leaf .leaf .leaf) .leaf .leaf) .leaf) .leaf
                (.split 24 ⟨728321,0,776844,0⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf))
          (.split 51 ⟨0,749488,672205,0⟩ .leaf
            (.split 52 ⟨0,704095,725446,0⟩ .leaf
              (.split 53 ⟨0,0,753124,711376⟩ .leaf .leaf
                (.split 6 ⟨732461,0,0,685400⟩
                  (.split 54 ⟨0,0,707310,744840⟩ .leaf .leaf .leaf
                    (.split 7 ⟨0,0,735100,731937⟩ .leaf .leaf (.tip 55 36)
                      (.split 55 ⟨729090,0,0,698641⟩
                        (.split 56 ⟨0,695415,742667,0⟩ .leaf
                          (.split 55 ⟨727404,0,0,700326⟩
                            (.split 57 ⟨0,0,745113,728343⟩ .leaf .leaf .leaf
                              (.split 56 ⟨0,692262,745821,0⟩ .leaf (.tip 8 36) .leaf .leaf)) .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf .leaf))) .leaf .leaf .leaf)
                (.split 6 ⟨732461,0,0,685400⟩
                  (.split 5 ⟨0,0,762418,691315⟩ .leaf .leaf
                    (.split 56 ⟨0,695415,742667,0⟩ .leaf
                      (.split 56 ⟨0,692262,745821,0⟩ .leaf
                        (.split 58 ⟨729238,0,0,698031⟩
                          (.split 59 ⟨0,0,761069,696945⟩ .leaf .leaf
                            (.split 56 ⟨0,690685,747397,0⟩ .leaf (.tip 55 36) .leaf .leaf) .leaf) .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf)
                    (.split 56 ⟨0,695415,742667,0⟩ .leaf
                      (.split 60 ⟨0,682923,762311,0⟩ .leaf
                        (.split 3 ⟨0,660349,773422,0⟩ .leaf .leaf
                          (.split 3 ⟨0,661432,772339,0⟩ .leaf .leaf
                            (.split 23 ⟨731139,0,765824,0⟩ (.tip 59 36) .leaf .leaf .leaf) .leaf) .leaf) .leaf .leaf) .leaf .leaf)) .leaf .leaf
                  (.split 23 ⟨734947,0,762016,0⟩
                    (.split 56 ⟨0,695415,742667,0⟩ .leaf
                      (.split 60 ⟨0,682923,762311,0⟩ .leaf
                        (.split 23 ⟨732382,0,764581,0⟩
                          (.split 3 ⟨0,660349,773422,0⟩ .leaf .leaf (.tip 23 54) .leaf) .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf) .leaf
                    (.split 56 ⟨0,695415,742667,0⟩ .leaf
                      (.split 56 ⟨0,692262,745821,0⟩ .leaf (.tip 61 54) .leaf .leaf) .leaf .leaf) .leaf)))
              (.split 62 ⟨673060,711203,0,0⟩ .leaf (.tip 55 36) .leaf .leaf) .leaf) .leaf .leaf) .leaf) .leaf .leaf)) .leaf
    (.split 6 ⟨732461,0,0,685400⟩
      (.split 63 ⟨0,0,596897,787366⟩ .leaf .leaf .leaf
        (.split 64 ⟨0,827952,538898,0⟩ .leaf
          (.split 65 ⟨0,770685,645091,0⟩ .leaf
            (.split 66 ⟨0,0,625113,755099⟩ .leaf .leaf .leaf
              (.split 62 ⟨673060,711203,0,0⟩ .leaf
                (.split 54 ⟨0,0,707310,744840⟩ .leaf .leaf .leaf
                  (.split 55 ⟨729090,0,0,698641⟩
                    (.split 7 ⟨0,0,735100,731937⟩ .leaf .leaf (.tip 67 28) (.tip 67 28)) .leaf .leaf .leaf)) .leaf .leaf)) .leaf .leaf) .leaf .leaf)) .leaf .leaf
      (.split 62 ⟨673060,711203,0,0⟩ .leaf
        (.split 68 ⟨885113,0,639952,0⟩
          (.split 69 ⟨818175,0,705592,0⟩
            (.split 70 ⟨764715,0,730389,0⟩
              (.split 52 ⟨0,704095,725446,0⟩ .leaf (.tip 61 54) .leaf .leaf) .leaf
              (.split 71 ⟨798545,0,715144,0⟩
                (.split 72 ⟨750366,610001,0,677302⟩ .leaf .leaf .leaf
                  (.split 73 ⟨787852,0,720878,0⟩
                    (.split 74 ⟨768614,0,728235,0⟩ .leaf .leaf
                      (.split 75 ⟨707586,709919,0,0⟩ .leaf (.tip 73 54) .leaf .leaf) .leaf) .leaf
                    (.split 75 ⟨707586,709919,0,0⟩ .leaf
                      (.split 76 ⟨793836,610001,712449,0⟩ (.tip 73 54) .leaf .leaf .leaf) .leaf .leaf) .leaf)) .leaf
                (.split 55 ⟨746258,0,0,681473⟩ .leaf .leaf .leaf
                  (.split 55 ⟨748221,0,0,679509⟩ .leaf .leaf .leaf
                    (.split 77 ⟨792666,704890,0,0⟩ .leaf
                      (.split 78 ⟨801426,610001,708668,0⟩ .leaf .leaf
                        (.split 55 ⟨749203,0,0,678527⟩ .leaf .leaf .leaf
                          (.split 79 ⟨810216,610001,702030,0⟩ .leaf .leaf .leaf .leaf)) .leaf) .leaf .leaf))) .leaf) .leaf) .leaf
            (.split 80 ⟨835236,678831,0,0⟩
              (.split 55 ⟨746258,0,0,681473⟩ .leaf .leaf .leaf
                (.split 77 ⟨792666,704890,0,0⟩ .leaf
                  (.split 55 ⟨748221,0,0,679509⟩ .leaf .leaf .leaf
                    (.split 81 ⟨819366,610001,697466,0⟩
                      (.split 55 ⟨749203,0,0,678527⟩ .leaf .leaf .leaf
                        (.split 79 ⟨810216,610001,702030,0⟩ .leaf .leaf .leaf .leaf)) .leaf
                      (.split 82 ⟨825066,691394,0,0⟩ .leaf
                        (.split 55 ⟨749203,0,0,678527⟩ .leaf .leaf .leaf
                          (.split 55 ⟨749694,0,0,678036⟩ .leaf .leaf .leaf
                            (.split 83 ⟨831786,610001,690752,0⟩ .leaf .leaf .leaf .leaf))) .leaf .leaf) .leaf)) .leaf .leaf))
              (.split 84 ⟨851106,610001,681732,0⟩
                (.split 55 ⟨746258,0,0,681473⟩ .leaf .leaf .leaf
                  (.split 83 ⟨831786,610001,690752,0⟩ (.tip 85 54) .leaf (.tip 86 36) .leaf))
                (.split 87 ⟨835113,0,697475,0⟩ .leaf .leaf
                  (.split 55 ⟨746258,0,0,681473⟩ .leaf .leaf .leaf
                    (.split 88 ⟨865560,0,689046,0⟩ .leaf .leaf (.tip 89 36) .leaf)) .leaf)
                (.split 55 ⟨746258,0,0,681473⟩ .leaf .leaf .leaf
                  (.split 55 ⟨748221,0,0,679509⟩ .leaf .leaf .leaf
                    (.split 90 ⟨862836,610001,672093,0⟩ (.tip 89 36) .leaf
                      (.split 91 ⟨875683,0,0,660740⟩ (.tip 89 36) .leaf .leaf .leaf) .leaf))) .leaf) .leaf .leaf) .leaf) .leaf
          (.split 92 ⟨885727,592686,0,0⟩ .leaf
            (.split 93 ⟨963096,0,569812,0⟩ (.tip 94 36) .leaf .leaf .leaf) .leaf .leaf) .leaf) .leaf .leaf)) .leaf)

private theorem checked :
    check rows weights 138999100 done proof ⟨1000000,1000000,1000000,1000000⟩ = true := by
  decide +kernel

theorem upper {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    weights.dot (levels n) ≤ 138999100 := by
  have hu := (Grid.initial hn hn14).point
  exact sound (valid hn hn14) (fun _ => finish (Grid.LastSix.both hn hn14)) hu checked

end Erdos699.Peaks.Eight.Clips.For1403
