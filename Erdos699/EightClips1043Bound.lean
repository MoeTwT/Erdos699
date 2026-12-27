module

public import Erdos699.EightClips1043Rows

/-!
# A weighted bound for the assignment 1, 0, 4, 3 at primes 2, 3, 5, 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Clips.For1043
open Nine

set_option maxHeartbeats 14000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

def weights : Quad := ⟨62,68,32,32⟩

def side0 : Quad := ⟨52,75,26,34⟩

def done (u : Quad) : Bool := decide (
  weights.dot u ≤ 140999500 ∨
  1020*weights.dot u + 544*149994000 ≤ 1020*140999500 +
    544*(51*u.a + 60*u.b + 30*u.c + 60*u.d) ∨
  1020*weights.dot u + 544*149994000 ≤ 1020*140999500 +
    544*(30*u.a + 60*u.b + 51*u.c + 60*u.d) ∨
  side0.dot u ≤ 136999500)

private theorem finish {x u : Quad} (hw : Grid.LastSix.Result x) (hu : x.LE u)
    (h10 : 136999500 < side0.dot x)
    (h : done u = true) : weights.dot x ≤ 140999500 := by
  obtain ⟨ha,hb,hc,hd⟩ := hu
  obtain ⟨he,hf⟩ := hw
  unfold done at h
  have hv := of_decide_eq_true h
  simp only [weights,side0,Quad.dot] at hv h10 ⊢
  rcases hv with h1|h2|h3|s0 <;> omega

private def proof : Tree :=
  (.split 0 ⟨673060,711203,0,0⟩
    (.split 1 ⟨0,801528,585220,0⟩ .leaf
      (.split 2 ⟨0,0,624640,755278⟩ .leaf .leaf
        (.split 3 ⟨0,0,463250,889807⟩ .leaf .leaf .leaf
          (.split 4 ⟨0,0,596897,787366⟩ .leaf .leaf
            (.split 5 ⟨591417,749962,0,859564⟩ .leaf .leaf .leaf
              (.split 6 ⟨615075,779981,0,836215⟩ .leaf (.tip 7 32) .leaf
                (.split 8 ⟨671571,745903,0,0⟩
                  (.split 9 ⟨0,0,589155,810747⟩ .leaf .leaf
                    (.split 8 ⟨670826,746647,0,0⟩
                      (.split 10 ⟨623828,791105,0,824275⟩ .leaf .leaf .leaf
                        (.split 8 ⟨670454,747020,0,0⟩
                          (.split 8 ⟨670268,747206,0,0⟩
                            (.split 11 ⟨629768,798529,0,814346⟩ .leaf (.tip 12 32) .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf)
                    (.split 8 ⟨670826,746647,0,0⟩
                      (.split 8 ⟨670454,747020,0,0⟩
                        (.split 8 ⟨670268,747206,0,0⟩
                          (.split 8 ⟨670175,747299,0,0⟩
                            (.split 13 ⟨0,0,596105,789449⟩ .leaf .leaf
                              (.split 8 ⟨670128,747345,0,0⟩
                                (.split 13 ⟨0,0,595709,789845⟩ .leaf .leaf (.tip 14 32) .leaf) .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf)))
            (.split 8 ⟨671571,745903,0,0⟩
              (.split 8 ⟨670826,746647,0,0⟩
                (.split 8 ⟨670454,747020,0,0⟩
                  (.split 15 ⟨0,0,622291,762142⟩ .leaf .leaf
                    (.split 8 ⟨670268,747206,0,0⟩
                      (.split 15 ⟨0,0,621117,763317⟩ .leaf .leaf
                        (.split 16 ⟨0,800627,608533,0⟩ .leaf
                          (.split 8 ⟨670175,747299,0,0⟩
                            (.split 15 ⟨0,0,620530,763904⟩ .leaf .leaf
                              (.split 16 ⟨0,800176,608983,0⟩ .leaf (.tip 13 32) .leaf .leaf) .leaf) .leaf .leaf .leaf) .leaf .leaf) .leaf) .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)))
        (.split 17 ⟨0,593221,862589,0⟩ .leaf .leaf
          (.split 18 ⟨0,704095,725446,0⟩ .leaf .leaf
            (.split 19 ⟨0,749488,672205,0⟩ .leaf .leaf
              (.split 20 ⟨0,770685,645091,0⟩ .leaf .leaf (.tip 8 62) .leaf) .leaf) .leaf) .leaf))
      (.split 21 ⟨0,898327,0,835330⟩ .leaf
        (.split 3 ⟨0,0,463250,889807⟩ .leaf .leaf
          (.split 5 ⟨591417,749962,0,859564⟩ .leaf .leaf .leaf
            (.split 22 ⟨633695,870533,0,0⟩
              (.split 23 ⟨577803,855509,0,829767⟩ .leaf .leaf .leaf (.tip 24 32))
              (.split 25 ⟨633866,803788,0,808050⟩ .leaf .leaf .leaf (.tip 26 62)) .leaf .leaf))
          (.split 27 ⟨0,827952,538898,0⟩ .leaf
            (.split 6 ⟨615075,779981,0,836215⟩ .leaf .leaf .leaf
              (.split 25 ⟨633866,803788,0,808050⟩ (.tip 28 32)
                (.split 8 ⟨671571,745903,0,0⟩
                  (.split 8 ⟨670826,746647,0,0⟩
                    (.split 10 ⟨623828,791105,0,824275⟩ .leaf .leaf .leaf
                      (.split 8 ⟨670454,747020,0,0⟩
                        (.split 11 ⟨629768,798529,0,814346⟩ .leaf .leaf .leaf (.tip 29 32)) .leaf .leaf .leaf)) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf
                (.split 8 ⟨671571,745903,0,0⟩
                  (.split 30 ⟨0,820431,560558,0⟩ .leaf
                    (.split 8 ⟨670826,746647,0,0⟩
                      (.split 31 ⟨0,814723,571531,0⟩ .leaf
                        (.split 8 ⟨670454,747020,0,0⟩
                          (.split 32 ⟨0,811314,577428,0⟩ .leaf
                            (.split 8 ⟨670268,747206,0,0⟩
                              (.split 33 ⟨0,807979,581551,0⟩ .leaf
                                (.split 8 ⟨670175,747299,0,0⟩
                                  (.split 8 ⟨670128,747345,0,0⟩
                                    (.split 8 ⟨670105,747369,0,0⟩
                                      (.split 8 ⟨670093,747380,0,0⟩
                                        (.split 34 ⟨636692,807341,0,804373⟩ .leaf (.tip 35 32) .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
                                (.split 8 ⟨670175,747299,0,0⟩
                                  (.split 34 ⟨636692,807341,0,804373⟩ .leaf .leaf .leaf
                                    (.split 8 ⟨670128,747345,0,0⟩
                                      (.split 8 ⟨670105,747369,0,0⟩
                                        (.split 32 ⟨0,810661,578082,0⟩ .leaf
                                          (.split 8 ⟨670093,747380,0,0⟩ (.tip 32 32) .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf)
                            (.split 8 ⟨670268,747206,0,0⟩
                              (.split 34 ⟨636692,807341,0,804373⟩ .leaf .leaf .leaf
                                (.split 8 ⟨670175,747299,0,0⟩
                                  (.split 8 ⟨670128,747345,0,0⟩
                                    (.split 36 ⟨640845,812622,0,799637⟩ .leaf (.tip 32 32) .leaf (.tip 31 32)) .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf)
                        (.split 8 ⟨670454,747020,0,0⟩
                          (.split 37 ⟨642236,814355,0,795817⟩ .leaf (.tip 38 32) .leaf
                            (.split 8 ⟨670268,747206,0,0⟩
                              (.split 8 ⟨670175,747299,0,0⟩
                                (.split 8 ⟨670128,747345,0,0⟩
                                  (.split 31 ⟨0,815549,570705,0⟩ .leaf .leaf
                                    (.split 8 ⟨670105,747369,0,0⟩
                                      (.split 31 ⟨0,815962,570292,0⟩ .leaf .leaf (.tip 39 32) .leaf) .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf)
                    (.split 8 ⟨670826,746647,0,0⟩
                      (.split 37 ⟨642236,814355,0,795817⟩ .leaf .leaf .leaf (.tip 39 32)) .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf)))
            (.split 22 ⟨633695,870533,0,0⟩
              (.split 23 ⟨577803,855509,0,829767⟩
                (.split 40 ⟨0,877409,477022,0⟩ .leaf .leaf .leaf .leaf)
                (.split 41 ⟨602471,816756,0,840017⟩ .leaf .leaf .leaf
                  (.split 42 ⟨0,847324,524102,0⟩ .leaf (.tip 43 32) (.tip 43 32) .leaf)) .leaf
                (.split 40 ⟨0,877409,477022,0⟩ .leaf
                  (.split 44 ⟨0,851890,520103,0⟩ .leaf (.tip 45 32)
                    (.split 46 ⟨613003,859446,0,797325⟩ .leaf .leaf .leaf (.tip 47 32)) .leaf)
                  (.split 46 ⟨613003,859446,0,797325⟩ .leaf .leaf .leaf (.tip 48 32)) .leaf))
              (.split 11 ⟨629768,798529,0,814346⟩
                (.split 49 ⟨576735,841189,0,842147⟩ .leaf .leaf .leaf
                  (.split 44 ⟨0,851890,520103,0⟩ .leaf (.tip 43 32)
                    (.split 50 ⟨607967,848679,0,819876⟩ .leaf .leaf .leaf (.tip 24 32)) .leaf)) .leaf .leaf
                (.split 51 ⟨655148,858547,0,0⟩
                  (.split 44 ⟨0,851890,520103,0⟩ .leaf
                    (.split 37 ⟨642236,814355,0,795817⟩ (.tip 52 32) .leaf .leaf (.tip 39 32))
                    (.split 37 ⟨642236,814355,0,795817⟩
                      (.split 46 ⟨613003,859446,0,797325⟩ .leaf .leaf .leaf
                        (.split 53 ⟨0,859601,513519,0⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf
                      (.split 54 ⟨646116,864943,0,0⟩
                        (.split 53 ⟨0,859601,513519,0⟩ .leaf .leaf (.tip 55 62) .leaf)
                        (.split 53 ⟨0,859601,513519,0⟩ .leaf (.tip 39 32)
                          (.split 56 ⟨647763,821583,0,788210⟩ .leaf .leaf .leaf (.tip 57 62)) .leaf) .leaf .leaf)) .leaf)
                  (.split 8 ⟨671571,745903,0,0⟩
                    (.split 56 ⟨647763,821583,0,788210⟩
                      (.split 42 ⟨0,847324,524102,0⟩ .leaf (.tip 58 32)
                        (.split 34 ⟨636692,807341,0,804373⟩ .leaf .leaf .leaf (.tip 59 32)) .leaf) .leaf .leaf
                      (.split 42 ⟨0,847324,524102,0⟩ .leaf
                        (.split 8 ⟨670826,746647,0,0⟩
                          (.split 8 ⟨670454,747020,0,0⟩
                            (.split 60 ⟨667457,836546,0,0⟩
                              (.split 61 ⟨665584,839546,0,0⟩
                                (.split 62 ⟨0,844384,530054,0⟩ .leaf (.tip 63 62) (.tip 64 62) .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
                        (.split 64 ⟨666891,840492,0,0⟩
                          (.split 64 ⟨664551,842832,0,0⟩
                            (.split 64 ⟨663381,844002,0,0⟩
                              (.split 44 ⟨0,851890,520103,0⟩ .leaf (.tip 39 32)
                                (.split 64 ⟨662796,844587,0,0⟩
                                  (.split 26 ⟨662129,851589,0,0⟩
                                    (.split 39 ⟨651987,826989,0,787136⟩ .leaf .leaf .leaf
                                      (.split 65 ⟨657858,858008,0,0⟩ (.tip 66 32)
                                        (.split 26 ⟨661795,851922,0,0⟩
                                          (.split 39 ⟨652345,827347,0,786420⟩ .leaf .leaf .leaf
                                            (.split 44 ⟨0,852272,519721,0⟩ .leaf .leaf
                                              (.split 39 ⟨652583,827585,0,785942⟩ .leaf .leaf .leaf
                                                (.split 67 ⟨659000,857633,0,0⟩ .leaf
                                                  (.split 26 ⟨661628,852089,0,0⟩
                                                    (.split 39 ⟨652743,827745,0,785624⟩ .leaf .leaf .leaf
                                                      (.split 66 ⟨0,856584,518672,0⟩ .leaf
                                                        (.split 39 ⟨652849,827851,0,785412⟩ .leaf .leaf .leaf (.tip 66 32))
                                                        (.split 57 ⟨659856,857364,0,0⟩ .leaf
                                                          (.split 39 ⟨652849,827851,0,785412⟩ .leaf .leaf .leaf
                                                            (.split 26 ⟨661545,852173,0,0⟩
                                                              (.split 39 ⟨652919,827921,0,785270⟩ .leaf .leaf .leaf
                                                                (.split 26 ⟨661503,852214,0,0⟩
                                                                  (.split 57 ⟨659991,857230,0,0⟩ .leaf
                                                                    (.split 39 ⟨652967,827969,0,785176⟩ .leaf .leaf .leaf
                                                                      (.split 39 ⟨652998,828000,0,785113⟩ .leaf .leaf .leaf
                                                                        (.split 26 ⟨661482,852235,0,0⟩
                                                                          (.split 57 ⟨660058,857163,0,0⟩ .leaf
                                                                            (.split 39 ⟨653019,828021,0,785071⟩ .leaf .leaf .leaf
                                                                              (.split 39 ⟨653033,828035,0,785043⟩ .leaf .leaf .leaf (.tip 66 32))) .leaf .leaf) .leaf .leaf .leaf))) .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf)) .leaf .leaf) .leaf)) .leaf .leaf .leaf) .leaf .leaf)) .leaf)) .leaf .leaf .leaf) .leaf .leaf)) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf)) .leaf .leaf .leaf) .leaf .leaf)) .leaf .leaf) .leaf)) .leaf
        (.split 68 ⟨0,922745,400482,0⟩ .leaf
          (.split 40 ⟨0,877409,477022,0⟩ .leaf
            (.split 27 ⟨0,827952,538898,0⟩ .leaf
              (.split 25 ⟨633866,803788,0,808050⟩ (.tip 28 32)
                (.split 8 ⟨671571,745903,0,0⟩
                  (.split 8 ⟨670826,746647,0,0⟩
                    (.split 10 ⟨623828,791105,0,824275⟩ .leaf .leaf .leaf
                      (.split 8 ⟨670454,747020,0,0⟩
                        (.split 11 ⟨629768,798529,0,814346⟩ .leaf .leaf .leaf (.tip 29 32)) .leaf .leaf .leaf)) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf
                (.split 8 ⟨671571,745903,0,0⟩
                  (.split 30 ⟨0,820431,560558,0⟩ .leaf
                    (.split 8 ⟨670826,746647,0,0⟩
                      (.split 31 ⟨0,814723,571531,0⟩ .leaf
                        (.split 8 ⟨670454,747020,0,0⟩
                          (.split 32 ⟨0,811314,577428,0⟩ .leaf
                            (.split 8 ⟨670268,747206,0,0⟩
                              (.split 33 ⟨0,807979,581551,0⟩ .leaf
                                (.split 8 ⟨670175,747299,0,0⟩
                                  (.split 8 ⟨670128,747345,0,0⟩
                                    (.split 8 ⟨670105,747369,0,0⟩
                                      (.split 8 ⟨670093,747380,0,0⟩
                                        (.split 34 ⟨636692,807341,0,804373⟩ .leaf (.tip 35 32) .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)
                                (.split 8 ⟨670175,747299,0,0⟩
                                  (.split 34 ⟨636692,807341,0,804373⟩ .leaf .leaf .leaf
                                    (.split 8 ⟨670128,747345,0,0⟩
                                      (.split 8 ⟨670105,747369,0,0⟩
                                        (.split 32 ⟨0,810661,578082,0⟩ .leaf
                                          (.split 8 ⟨670093,747380,0,0⟩ (.tip 32 32) .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf)
                            (.split 8 ⟨670268,747206,0,0⟩
                              (.split 34 ⟨636692,807341,0,804373⟩ .leaf .leaf .leaf
                                (.split 8 ⟨670175,747299,0,0⟩
                                  (.split 8 ⟨670128,747345,0,0⟩
                                    (.split 36 ⟨640845,812622,0,799637⟩ .leaf (.tip 32 32) .leaf (.tip 31 32)) .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf)
                        (.split 8 ⟨670454,747020,0,0⟩
                          (.split 37 ⟨642236,814355,0,795817⟩ .leaf (.tip 38 32) .leaf
                            (.split 8 ⟨670268,747206,0,0⟩
                              (.split 8 ⟨670175,747299,0,0⟩
                                (.split 8 ⟨670128,747345,0,0⟩
                                  (.split 31 ⟨0,815549,570705,0⟩ .leaf .leaf
                                    (.split 8 ⟨670105,747369,0,0⟩
                                      (.split 31 ⟨0,815962,570292,0⟩ .leaf .leaf (.tip 39 32) .leaf) .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf)
                    (.split 8 ⟨670826,746647,0,0⟩
                      (.split 37 ⟨642236,814355,0,795817⟩ .leaf .leaf .leaf (.tip 39 32)) .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf))
              (.split 51 ⟨655148,858547,0,0⟩
                (.split 44 ⟨0,851890,520103,0⟩ .leaf
                  (.split 25 ⟨633866,803788,0,808050⟩ (.tip 28 32) .leaf .leaf
                    (.split 37 ⟨642236,814355,0,795817⟩ .leaf .leaf .leaf (.tip 39 32)))
                  (.split 46 ⟨613003,859446,0,797325⟩ (.tip 69 32)
                    (.split 25 ⟨633866,803788,0,808050⟩ (.tip 28 32) .leaf .leaf
                      (.split 37 ⟨642236,814355,0,795817⟩ .leaf .leaf .leaf (.tip 39 32))) .leaf
                    (.split 22 ⟨633695,870533,0,0⟩ (.tip 47 32)
                      (.split 54 ⟨646116,864943,0,0⟩
                        (.split 53 ⟨0,859601,513519,0⟩ .leaf .leaf
                          (.split 70 ⟨0,865573,508035,0⟩ .leaf .leaf (.tip 55 62) .leaf) .leaf)
                        (.split 53 ⟨0,859601,513519,0⟩ .leaf (.tip 39 32)
                          (.split 56 ⟨647763,821583,0,788210⟩ .leaf .leaf .leaf (.tip 57 62)) .leaf) .leaf .leaf) .leaf .leaf)) .leaf)
                (.split 37 ⟨642236,814355,0,795817⟩
                  (.split 42 ⟨0,847324,524102,0⟩ .leaf (.tip 28 32)
                    (.split 11 ⟨629768,798529,0,814346⟩ .leaf .leaf .leaf (.tip 58 32)) .leaf) (.tip 28 32) .leaf
                  (.split 8 ⟨671571,745903,0,0⟩
                    (.split 42 ⟨0,847324,524102,0⟩ .leaf
                      (.split 8 ⟨670826,746647,0,0⟩
                        (.split 56 ⟨647763,821583,0,788210⟩ .leaf .leaf .leaf
                          (.split 8 ⟨670454,747020,0,0⟩
                            (.split 60 ⟨667457,836546,0,0⟩
                              (.split 61 ⟨665584,839546,0,0⟩
                                (.split 62 ⟨0,844384,530054,0⟩ .leaf (.tip 63 62) (.tip 64 62) .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf)
                      (.split 64 ⟨666891,840492,0,0⟩
                        (.split 64 ⟨664551,842832,0,0⟩
                          (.split 56 ⟨647763,821583,0,788210⟩ .leaf .leaf .leaf
                            (.split 64 ⟨663381,844002,0,0⟩
                              (.split 44 ⟨0,851890,520103,0⟩ .leaf (.tip 39 32)
                                (.split 64 ⟨662796,844587,0,0⟩
                                  (.split 26 ⟨662129,851589,0,0⟩
                                    (.split 39 ⟨651987,826989,0,787136⟩ .leaf .leaf .leaf
                                      (.split 65 ⟨657858,858008,0,0⟩ (.tip 66 32)
                                        (.split 26 ⟨661795,851922,0,0⟩
                                          (.split 39 ⟨652345,827347,0,786420⟩ .leaf .leaf .leaf
                                            (.split 44 ⟨0,852272,519721,0⟩ .leaf .leaf
                                              (.split 39 ⟨652583,827585,0,785942⟩ .leaf .leaf .leaf
                                                (.split 67 ⟨659000,857633,0,0⟩ .leaf
                                                  (.split 26 ⟨661628,852089,0,0⟩
                                                    (.split 39 ⟨652743,827745,0,785624⟩ .leaf .leaf .leaf
                                                      (.split 66 ⟨0,856584,518672,0⟩ .leaf
                                                        (.split 39 ⟨652849,827851,0,785412⟩ .leaf .leaf .leaf (.tip 66 32))
                                                        (.split 57 ⟨659856,857364,0,0⟩ .leaf
                                                          (.split 39 ⟨652849,827851,0,785412⟩ .leaf .leaf .leaf
                                                            (.split 26 ⟨661545,852173,0,0⟩
                                                              (.split 39 ⟨652919,827921,0,785270⟩ .leaf .leaf .leaf
                                                                (.split 26 ⟨661503,852214,0,0⟩
                                                                  (.split 57 ⟨659991,857230,0,0⟩ .leaf
                                                                    (.split 39 ⟨652967,827969,0,785176⟩ .leaf .leaf .leaf
                                                                      (.split 39 ⟨652998,828000,0,785113⟩ .leaf .leaf .leaf
                                                                        (.split 26 ⟨661482,852235,0,0⟩
                                                                          (.split 57 ⟨660058,857163,0,0⟩ .leaf
                                                                            (.split 39 ⟨653019,828021,0,785071⟩ .leaf .leaf .leaf
                                                                              (.split 39 ⟨653033,828035,0,785043⟩ .leaf .leaf .leaf (.tip 66 32))) .leaf .leaf) .leaf .leaf .leaf))) .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf)) .leaf .leaf) .leaf)) .leaf .leaf .leaf) .leaf .leaf)) .leaf)) .leaf .leaf .leaf) .leaf .leaf)) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf) (.tip 71 62) .leaf .leaf) .leaf) .leaf .leaf .leaf)) .leaf .leaf) .leaf)
            (.split 22 ⟨633695,870533,0,0⟩
              (.split 72 ⟨602379,896015,0,773818⟩
                (.split 73 ⟨0,896271,449532,0⟩ .leaf .leaf (.tip 74 32) .leaf)
                (.split 46 ⟨613003,859446,0,797325⟩ .leaf .leaf .leaf .leaf) .leaf
                (.split 73 ⟨0,896271,449532,0⟩ .leaf .leaf (.tip 48 32) .leaf))
              (.split 37 ⟨642236,814355,0,795817⟩ (.tip 28 32) .leaf .leaf (.tip 26 62)) .leaf .leaf) .leaf)
          (.split 75 ⟨565201,933425,0,0⟩
            (.split 76 ⟨0,958117,0,727643⟩ .leaf .leaf .leaf .leaf)
            (.split 22 ⟨633695,870533,0,0⟩
              (.split 72 ⟨602379,896015,0,773818⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf) .leaf)) .leaf)
    (.split 77 ⟨732461,0,0,685400⟩
      (.split 2 ⟨0,0,624640,755278⟩ .leaf .leaf
        (.split 78 ⟨629294,0,0,883359⟩ .leaf .leaf .leaf
          (.split 4 ⟨0,0,596897,787366⟩ .leaf .leaf .leaf .leaf))
        (.split 17 ⟨0,593221,862589,0⟩ .leaf .leaf
          (.split 79 ⟨0,0,762418,691315⟩ .leaf .leaf .leaf
            (.split 80 ⟨0,675113,780786,0⟩ .leaf .leaf .leaf .leaf)) .leaf)) .leaf .leaf
      (.split 81 ⟨747013,0,743362,0⟩
        (.split 17 ⟨0,593221,862589,0⟩ .leaf .leaf
          (.split 80 ⟨0,675113,780786,0⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf
        (.split 82 ⟨885727,592686,0,0⟩
          (.split 83 ⟨835236,678831,0,0⟩
            (.split 84 ⟨798545,0,715144,0⟩
              (.split 85 ⟨707586,709919,0,0⟩ .leaf
                (.split 86 ⟨750366,610001,0,677302⟩ .leaf .leaf .leaf
                  (.split 87 ⟨0,702613,729020,0⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf) .leaf
              (.split 88 ⟨792666,704890,0,0⟩ .leaf
                (.split 86 ⟨750366,610001,0,677302⟩ .leaf .leaf .leaf
                  (.split 89 ⟨825066,691394,0,0⟩
                    (.split 90 ⟨810216,610001,702030,0⟩ .leaf .leaf
                      (.split 91 ⟨820056,699496,0,0⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf)) .leaf .leaf) .leaf)
            (.split 92 ⟨818175,0,705592,0⟩ .leaf .leaf
              (.split 93 ⟨746258,0,0,681473⟩ .leaf .leaf .leaf
                (.split 94 ⟨851106,610001,681732,0⟩ .leaf .leaf
                  (.split 95 ⟨865566,668943,0,0⟩ .leaf
                    (.split 93 ⟨748221,0,0,679509⟩ .leaf .leaf .leaf
                      (.split 96 ⟨875683,0,0,660740⟩ .leaf .leaf .leaf .leaf)) .leaf .leaf) .leaf)) .leaf) .leaf .leaf)
          (.split 97 ⟨885113,0,639952,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf)) .leaf .leaf)

private theorem checked :
    check rows weights 140999500 done proof ⟨1000000,1000000,1000000,1000000⟩ = true := by
  decide +kernel

theorem upper {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n)
    (h10 : 136999500 < side0.dot (levels n)) :
    weights.dot (levels n) ≤ 140999500 := by
  have hu := (Grid.initial hn hn14).point
  exact sound (valid hn hn14) (fun _ hu => finish (Grid.LastSix.both hn hn14) hu h10) hu checked

end Erdos699.Peaks.Eight.Clips.For1043
