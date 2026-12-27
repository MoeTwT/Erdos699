module

public import Erdos699.EightClips1304Rows

/-!
# A weighted bound for the assignment 1, 3, 0, 4 at primes 2, 3, 5, 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Clips.For1304
open Nine

set_option maxHeartbeats 14000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

def weights : Quad := ⟨54,36,72,28⟩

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
    (.split 1 ⟨0,801528,585220,0⟩ .leaf
      (.split 2 ⟨0,0,624640,755278⟩ .leaf .leaf .leaf
        (.split 3 ⟨0,658183,775588,0⟩ .leaf
          (.split 4 ⟨644150,0,881460,0⟩
            (.split 5 ⟨0,0,839018,622879⟩ .leaf .leaf
              (.split 6 ⟨0,0,762418,691315⟩ .leaf .leaf .leaf .leaf)
              (.split 7 ⟨0,593221,862589,0⟩ .leaf
                (.split 8 ⟨573889,0,960581,0⟩
                  (.split 9 ⟨0,552204,945713,0⟩ .leaf
                    (.split 10 ⟨0,0,918483,597827⟩ .leaf .leaf .leaf (.tip 11 54)) .leaf .leaf) .leaf
                  (.split 12 ⟨609493,0,937546,0⟩
                    (.split 10 ⟨0,0,918483,597827⟩ .leaf .leaf .leaf
                      (.split 9 ⟨0,552204,945713,0⟩ .leaf .leaf (.tip 13 36) .leaf)) .leaf
                    (.split 10 ⟨0,0,918483,597827⟩ .leaf .leaf
                      (.split 5 ⟨0,0,841719,620177⟩ .leaf .leaf .leaf
                        (.split 14 ⟨0,0,902023,613351⟩ .leaf .leaf .leaf
                          (.split 13 ⟨0,589467,898431,0⟩ .leaf
                            (.split 15 ⟨643430,0,883971,0⟩
                              (.split 13 ⟨0,587590,900308,0⟩ .leaf
                                (.split 15 ⟨643070,0,884331,0⟩ (.tip 16 28) .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf)))
                      (.split 17 ⟨0,583005,915267,0⟩ .leaf
                        (.split 18 ⟨635634,0,920231,0⟩
                          (.split 19 ⟨0,578329,924335,0⟩ .leaf
                            (.split 20 ⟨0,0,927465,595167⟩ .leaf .leaf .leaf
                              (.split 21 ⟨634669,0,923482,0⟩
                                (.split 22 ⟨0,0,930552,593344⟩ .leaf .leaf .leaf
                                  (.split 21 ⟨634187,0,923965,0⟩
                                    (.split 23 ⟨0,577513,926938,0⟩ .leaf
                                      (.split 24 ⟨609968,0,937340,0⟩ .leaf .leaf
                                        (.split 21 ⟨633946,0,924206,0⟩
                                          (.split 25 ⟨0,0,932635,592104⟩ .leaf .leaf .leaf
                                            (.split 23 ⟨0,577105,927346,0⟩ .leaf
                                              (.split 24 ⟨610071,0,937237,0⟩ .leaf .leaf
                                                (.split 21 ⟨633825,0,924326,0⟩ (.tip 26 28) .leaf .leaf .leaf) .leaf) .leaf .leaf)) .leaf .leaf .leaf) .leaf) .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf)) .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf)) .leaf) .leaf) .leaf .leaf)) .leaf
            (.split 6 ⟨0,0,762418,691315⟩ .leaf .leaf
              (.split 27 ⟨732461,0,0,685400⟩ (.tip 28 28) .leaf .leaf .leaf)
              (.split 29 ⟨709470,0,814641,0⟩
                (.split 30 ⟨0,0,813763,647274⟩ .leaf .leaf
                  (.split 31 ⟨0,644967,799971,0⟩ .leaf
                    (.split 32 ⟨0,0,787613,682980⟩ .leaf .leaf .leaf
                      (.split 33 ⟨0,0,795113,680246⟩ .leaf .leaf .leaf
                        (.split 31 ⟨0,643104,801834,0⟩ .leaf
                          (.split 34 ⟨0,0,813142,650689⟩ .leaf .leaf (.tip 31 36) .leaf) .leaf .leaf))) .leaf .leaf)
                  (.split 7 ⟨0,593221,862589,0⟩ .leaf
                    (.split 5 ⟨0,0,839018,622879⟩ .leaf .leaf .leaf
                      (.split 35 ⟨688089,0,857493,0⟩
                        (.split 35 ⟨684836,0,860745,0⟩
                          (.split 5 ⟨0,0,841719,620177⟩ .leaf .leaf .leaf (.tip 35 54)) .leaf .leaf .leaf) .leaf .leaf .leaf))
                    (.split 31 ⟨0,644967,799971,0⟩ .leaf
                      (.split 5 ⟨0,0,839018,622879⟩ .leaf .leaf
                        (.split 36 ⟨704036,0,824325,0⟩
                          (.split 31 ⟨0,643104,801834,0⟩ .leaf
                            (.split 5 ⟨0,0,836316,625580⟩ .leaf .leaf
                              (.split 31 ⟨0,642173,802766,0⟩ .leaf
                                (.split 5 ⟨0,0,834965,626931⟩ .leaf .leaf
                                  (.split 37 ⟨0,0,831249,642019⟩ .leaf .leaf (.tip 38 54)
                                    (.split 31 ⟨0,641707,803231,0⟩ .leaf
                                      (.split 38 ⟨703001,0,828031,0⟩
                                        (.split 5 ⟨0,0,834290,627607⟩ .leaf .leaf
                                          (.split 31 ⟨0,641474,803464,0⟩ .leaf
                                            (.split 38 ⟨702484,0,828549,0⟩ (.tip 37 28) .leaf .leaf .leaf) .leaf .leaf) .leaf) .leaf .leaf .leaf) .leaf .leaf)) .leaf) .leaf .leaf) (.tip 39 36)) .leaf .leaf) .leaf (.tip 31 36) .leaf)
                        (.split 39 ⟨0,632476,837459,0⟩ .leaf
                          (.split 36 ⟨704036,0,824325,0⟩
                            (.split 35 ⟨688793,0,856788,0⟩
                              (.split 39 ⟨0,630199,839735,0⟩ .leaf
                                (.split 5 ⟨0,0,841719,620177⟩ .leaf .leaf .leaf
                                  (.split 39 ⟨0,629061,840874,0⟩ .leaf (.tip 35 54) .leaf .leaf)) .leaf .leaf) .leaf
                              (.split 40 ⟨701158,0,843136,0⟩
                                (.split 35 ⟨691694,0,853888,0⟩
                                  (.split 39 ⟨0,630199,839735,0⟩ .leaf
                                    (.split 5 ⟨0,0,841719,620177⟩ .leaf .leaf .leaf (.tip 35 54)) .leaf .leaf) .leaf
                                  (.split 39 ⟨0,630199,839735,0⟩ .leaf
                                    (.split 5 ⟨0,0,841719,620177⟩ .leaf .leaf .leaf
                                      (.split 35 ⟨693144,0,852438,0⟩ .leaf .leaf
                                        (.split 39 ⟨0,629061,840874,0⟩ .leaf
                                          (.split 41 ⟨699111,0,848900,0⟩
                                            (.split 5 ⟨0,0,843070,618826⟩ .leaf .leaf .leaf
                                              (.split 39 ⟨0,628492,841443,0⟩ .leaf
                                                (.split 35 ⟨693869,0,851713,0⟩ .leaf .leaf (.tip 42 54) .leaf) .leaf .leaf)) .leaf .leaf .leaf) .leaf .leaf) .leaf)) .leaf .leaf) .leaf) .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf) (.tip 38 54) .leaf)) .leaf .leaf) .leaf)) .leaf
                (.split 43 ⟨728321,0,776844,0⟩
                  (.split 44 ⟨718997,0,795021,0⟩
                    (.split 31 ⟨0,644967,799971,0⟩ .leaf
                      (.split 32 ⟨0,0,787613,682980⟩ .leaf .leaf .leaf
                        (.split 45 ⟨713446,0,807420,0⟩
                          (.split 33 ⟨0,0,795113,680246⟩ .leaf .leaf .leaf
                            (.split 34 ⟨0,0,813581,650250⟩ .leaf .leaf
                              (.split 31 ⟨0,643104,801834,0⟩ .leaf
                                (.split 45 ⟨710966,0,809900,0⟩
                                  (.split 34 ⟨0,0,813051,650780⟩ .leaf .leaf (.tip 45 54) .leaf) .leaf (.tip 45 54) .leaf) .leaf .leaf) .leaf)) .leaf
                          (.split 33 ⟨0,0,795113,680246⟩ .leaf .leaf .leaf (.tip 45 54)) .leaf))
                      (.split 46 ⟨0,0,783805,684416⟩ .leaf .leaf .leaf
                        (.split 3 ⟨0,656017,777754,0⟩ .leaf
                          (.split 3 ⟨0,654934,778837,0⟩ .leaf
                            (.split 33 ⟨0,0,795113,680246⟩ .leaf .leaf .leaf (.tip 31 36)) .leaf .leaf) .leaf .leaf)) .leaf) .leaf
                    (.split 46 ⟨0,0,783805,684416⟩ .leaf .leaf .leaf
                      (.split 43 ⟨725946,0,779220,0⟩
                        (.split 3 ⟨0,656017,777754,0⟩ .leaf
                          (.split 43 ⟨724758,0,780407,0⟩
                            (.split 3 ⟨0,654934,778837,0⟩ .leaf
                              (.split 43 ⟨724164,0,781001,0⟩ (.tip 47 28) .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf .leaf)) .leaf) .leaf (.tip 48 54) .leaf) .leaf)) .leaf)
          (.split 49 ⟨0,749488,672205,0⟩ .leaf
            (.split 50 ⟨0,704095,725446,0⟩ .leaf
              (.split 51 ⟨0,0,753124,711376⟩ .leaf .leaf
                (.split 27 ⟨732461,0,0,685400⟩
                  (.split 52 ⟨0,0,707310,744840⟩ .leaf .leaf .leaf
                    (.split 53 ⟨0,0,735100,731937⟩ .leaf .leaf .leaf
                      (.split 54 ⟨729090,0,0,698641⟩
                        (.split 55 ⟨0,702613,729020,0⟩ .leaf
                          (.split 54 ⟨727404,0,0,700326⟩
                            (.split 56 ⟨0,0,745113,728343⟩ .leaf .leaf .leaf
                              (.split 54 ⟨726561,0,0,701169⟩
                                (.split 28 ⟨0,0,751545,718594⟩ .leaf .leaf (.tip 28 28) .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf .leaf))) .leaf .leaf (.tip 57 54))
                (.split 58 ⟨0,682923,762311,0⟩ .leaf
                  (.split 48 ⟨734947,0,762016,0⟩
                    (.split 6 ⟨0,0,762418,691315⟩ .leaf .leaf (.tip 54 28)
                      (.split 3 ⟨0,660349,773422,0⟩ .leaf .leaf
                        (.split 48 ⟨732382,0,764581,0⟩
                          (.split 3 ⟨0,661432,772339,0⟩ .leaf .leaf (.tip 59 36) .leaf) .leaf .leaf .leaf) .leaf)) .leaf
                    (.split 27 ⟨732461,0,0,685400⟩ .leaf .leaf .leaf .leaf) .leaf)
                  (.split 27 ⟨732461,0,0,685400⟩
                    (.split 55 ⟨0,702613,729020,0⟩ .leaf
                      (.split 60 ⟨729238,0,0,698031⟩
                        (.split 61 ⟨0,692493,760113,0⟩ .leaf (.tip 62 36)
                          (.split 63 ⟨0,702110,730632,0⟩ .leaf
                            (.split 54 ⟨727478,0,0,700252⟩
                              (.split 64 ⟨0,695396,758634,0⟩ .leaf .leaf
                                (.split 63 ⟨0,701858,730883,0⟩ .leaf
                                  (.split 54 ⟨726598,0,0,701132⟩ (.tip 65 36) .leaf .leaf .leaf) .leaf .leaf) .leaf) .leaf .leaf .leaf) .leaf .leaf) .leaf) .leaf .leaf
                        (.split 61 ⟨0,692493,760113,0⟩ .leaf .leaf (.tip 65 36) .leaf)) .leaf .leaf) .leaf .leaf
                    (.split 55 ⟨0,702613,729020,0⟩ .leaf
                      (.split 48 ⟨737364,0,759598,0⟩ (.tip 65 36) .leaf
                        (.split 57 ⟨745306,0,751469,0⟩
                          (.split 63 ⟨0,702110,730632,0⟩ .leaf
                            (.split 48 ⟨738721,0,758242,0⟩ (.tip 65 36) .leaf
                              (.split 66 ⟨744263,0,753246,0⟩
                                (.split 63 ⟨0,701858,730883,0⟩ .leaf
                                  (.split 67 ⟨737967,0,0,683742⟩ .leaf .leaf .leaf
                                    (.split 48 ⟨739399,0,757564,0⟩ .leaf .leaf
                                      (.split 63 ⟨0,701732,731009,0⟩ .leaf
                                        (.split 68 ⟨743549,0,754701,0⟩
                                          (.split 69 ⟨739385,0,0,682752⟩ .leaf .leaf .leaf
                                            (.split 48 ⟨739738,0,757225,0⟩ .leaf .leaf (.tip 70 54) .leaf)) .leaf .leaf .leaf) .leaf .leaf) .leaf)) .leaf .leaf) .leaf .leaf .leaf) .leaf) .leaf .leaf) .leaf .leaf .leaf) .leaf) .leaf .leaf)) .leaf))
              (.split 71 ⟨673060,711203,0,0⟩ .leaf (.tip 54 28) .leaf .leaf) .leaf) .leaf .leaf) .leaf)) .leaf .leaf) .leaf
    (.split 71 ⟨673060,711203,0,0⟩
      (.split 72 ⟨0,827952,538898,0⟩ .leaf
        (.split 73 ⟨0,0,596897,787366⟩ .leaf .leaf .leaf
          (.split 74 ⟨0,770685,645091,0⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf)
      (.split 27 ⟨732461,0,0,685400⟩
        (.split 73 ⟨0,0,596897,787366⟩ .leaf .leaf .leaf
          (.split 75 ⟨0,0,625113,755099⟩ .leaf .leaf .leaf
            (.split 52 ⟨0,0,707310,744840⟩ .leaf .leaf .leaf
              (.split 50 ⟨0,704095,725446,0⟩ .leaf (.tip 76 28) .leaf .leaf)))) .leaf .leaf
        (.split 77 ⟨885113,0,639952,0⟩
          (.split 78 ⟨808231,0,705988,0⟩
            (.split 79 ⟨765649,0,731201,0⟩
              (.split 50 ⟨0,704095,725446,0⟩ .leaf
                (.split 54 ⟨746258,0,0,681473⟩ .leaf .leaf .leaf (.tip 80 54)) .leaf .leaf) .leaf
              (.split 81 ⟨785070,0,722263,0⟩
                (.split 54 ⟨746258,0,0,681473⟩ .leaf .leaf .leaf
                  (.split 82 ⟨707586,709919,0,0⟩ .leaf
                    (.split 79 ⟨768208,0,728641,0⟩ .leaf .leaf
                      (.split 83 ⟨750366,610001,0,677302⟩ .leaf .leaf .leaf
                        (.split 79 ⟨769488,0,727361,0⟩ .leaf .leaf
                          (.split 79 ⟨770128,0,726721,0⟩ .leaf .leaf (.tip 81 54) .leaf) .leaf)) .leaf) .leaf .leaf)) .leaf
                (.split 83 ⟨750366,610001,0,677302⟩ .leaf .leaf .leaf
                  (.split 84 ⟨793836,610001,712449,0⟩
                    (.split 82 ⟨707586,709919,0,0⟩ .leaf
                      (.split 81 ⟨787439,0,719894,0⟩ (.tip 81 54) .leaf
                        (.split 81 ⟨788623,0,718709,0⟩ .leaf .leaf
                          (.split 85 ⟨792380,705040,0,0⟩ (.tip 81 54) .leaf .leaf .leaf) .leaf) .leaf) .leaf .leaf) .leaf
                    (.split 82 ⟨707586,709919,0,0⟩ .leaf
                      (.split 86 ⟨792666,704890,0,0⟩ .leaf
                        (.split 87 ⟨801426,610001,708668,0⟩ .leaf .leaf (.tip 78 54) .leaf) .leaf .leaf) .leaf .leaf) .leaf)) .leaf) .leaf) .leaf
            (.split 88 ⟨835236,678831,0,0⟩
              (.split 54 ⟨746258,0,0,681473⟩ .leaf .leaf .leaf
                (.split 86 ⟨792666,704890,0,0⟩ .leaf
                  (.split 89 ⟨817988,0,700783,0⟩
                    (.split 83 ⟨750366,610001,0,677302⟩ .leaf .leaf .leaf
                      (.split 90 ⟨810216,610001,702030,0⟩ .leaf .leaf
                        (.split 89 ⟨817457,0,701314,0⟩
                          (.split 85 ⟨792558,704862,0,0⟩ .leaf
                            (.split 91 ⟨810396,610001,701964,0⟩ .leaf .leaf (.tip 89 54) .leaf) .leaf .leaf) .leaf (.tip 89 54) .leaf) .leaf)) .leaf
                    (.split 92 ⟨825066,691394,0,0⟩
                      (.split 54 ⟨748221,0,0,679509⟩ .leaf .leaf .leaf
                        (.split 54 ⟨749203,0,0,678527⟩ .leaf .leaf .leaf
                          (.split 83 ⟨750366,610001,0,677302⟩ .leaf .leaf .leaf
                            (.split 93 ⟨820056,699496,0,0⟩
                              (.split 94 ⟨818676,700939,0,0⟩ (.tip 89 54) .leaf .leaf .leaf)
                              (.split 95 ⟨819366,610001,697466,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))))
                      (.split 54 ⟨748221,0,0,679509⟩ .leaf .leaf .leaf
                        (.split 54 ⟨749203,0,0,678527⟩ .leaf .leaf .leaf
                          (.split 95 ⟨819366,610001,697466,0⟩ .leaf .leaf
                            (.split 54 ⟨749694,0,0,678036⟩ .leaf .leaf .leaf
                              (.split 96 ⟨831786,610001,690752,0⟩ (.tip 97 36) .leaf .leaf .leaf)) .leaf))) .leaf .leaf) .leaf) .leaf .leaf))
              (.split 98 ⟨851106,610001,681732,0⟩
                (.split 89 ⟨817988,0,700783,0⟩ .leaf .leaf
                  (.split 54 ⟨746258,0,0,681473⟩ .leaf .leaf .leaf
                    (.split 96 ⟨831786,610001,690752,0⟩ .leaf .leaf (.tip 99 28) .leaf)) .leaf)
                (.split 100 ⟨835113,0,697475,0⟩ .leaf .leaf (.tip 101 28) .leaf)
                (.split 54 ⟨746258,0,0,681473⟩ .leaf .leaf .leaf
                  (.split 102 ⟨862836,610001,672093,0⟩ (.tip 101 28) .leaf
                    (.split 54 ⟨748221,0,0,679509⟩ .leaf .leaf .leaf
                      (.split 103 ⟨865566,668943,0,0⟩ .leaf
                        (.split 104 ⟨875683,0,0,660740⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)) .leaf)) .leaf) .leaf .leaf) .leaf) .leaf
          (.split 105 ⟨885727,592686,0,0⟩ .leaf
            (.split 106 ⟨963096,0,569812,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf)) .leaf .leaf) .leaf)

private theorem checked :
    check rows weights 138999100 done proof ⟨1000000,1000000,1000000,1000000⟩ = true := by
  decide +kernel

theorem upper {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    weights.dot (levels n) ≤ 138999100 := by
  have hu := (Grid.initial hn hn14).point
  exact sound (valid hn hn14) (fun _ => finish (Grid.LastSix.both hn hn14)) hu checked

end Erdos699.Peaks.Eight.Clips.For1304
