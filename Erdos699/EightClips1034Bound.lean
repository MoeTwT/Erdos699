module

public import Erdos699.EightClips1034Rows

/-!
# A weighted bound for the assignment 1, 0, 3, 4 at primes 2, 3, 5, 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Clips.For1034
open Nine

set_option maxHeartbeats 14000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

def weights : Quad := ⟨52,75,34,26⟩

def done (u : Quad) : Bool := decide (
  weights.dot u ≤ 136999100 ∨
  1020*weights.dot u + 442*149994000 ≤ 1020*136999100 +
    442*(51*u.a + 60*u.b + 30*u.c + 60*u.d) ∨
  1020*weights.dot u + 442*149994000 ≤ 1020*136999100 +
    442*(30*u.a + 60*u.b + 51*u.c + 60*u.d))

private theorem finish {x u : Quad} (hw : Grid.LastSix.Result x) (hu : x.LE u)
    (h : done u = true) : weights.dot x ≤ 136999100 := by
  obtain ⟨ha,hb,hc,hd⟩ := hu
  obtain ⟨he,hf⟩ := hw
  unfold done at h
  have hv := of_decide_eq_true h
  simp only [weights,Quad.dot] at hv ⊢
  rcases hv with h1|h2|h3 <;> omega

private def proof : Tree :=
  (.split 0 ⟨673060,711203,0,0⟩
    (.split 1 ⟨0,801528,585220,0⟩ .leaf
      (.split 2 ⟨0,0,624640,755278⟩ .leaf .leaf
        (.split 3 ⟨0,0,463250,889807⟩ .leaf .leaf .leaf
          (.split 4 ⟨0,0,596897,787366⟩ .leaf .leaf .leaf .leaf))
        (.split 5 ⟨0,593221,862589,0⟩ .leaf .leaf
          (.split 6 ⟨0,704095,725446,0⟩ .leaf .leaf
            (.split 7 ⟨0,749488,672205,0⟩ .leaf .leaf
              (.split 8 ⟨0,770685,645091,0⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf) .leaf))
      (.split 9 ⟨0,922745,400482,0⟩ .leaf
        (.split 10 ⟨0,877409,477022,0⟩ .leaf
          (.split 3 ⟨0,0,463250,889807⟩ .leaf .leaf
            (.split 11 ⟨591417,749962,0,859564⟩ .leaf .leaf .leaf
              (.split 12 ⟨633866,803788,0,808050⟩ .leaf .leaf .leaf (.tip 13 52)))
            (.split 14 ⟨0,827952,538898,0⟩ .leaf
              (.split 15 ⟨620754,787099,0,827773⟩ .leaf .leaf .leaf
                (.split 16 ⟨636692,807341,0,804373⟩ .leaf .leaf .leaf
                  (.split 17 ⟨671571,745903,0,0⟩
                    (.split 18 ⟨0,820431,560558,0⟩ .leaf
                      (.split 17 ⟨670826,746647,0,0⟩
                        (.split 19 ⟨0,807979,581551,0⟩ .leaf .leaf (.tip 20 26) .leaf) .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf .leaf)))
              (.split 21 ⟨602471,816756,0,840017⟩
                (.split 22 ⟨0,851890,520103,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf
                (.split 23 ⟨655148,858547,0,0⟩
                  (.split 22 ⟨0,851890,520103,0⟩ .leaf
                    (.split 12 ⟨633866,803788,0,808050⟩ (.tip 24 26) .leaf .leaf (.tip 25 34))
                    (.split 26 ⟨613003,859446,0,797325⟩ (.tip 27 26)
                      (.split 12 ⟨633866,803788,0,808050⟩ .leaf .leaf .leaf (.tip 28 26)) .leaf
                      (.split 29 ⟨633695,870533,0,0⟩ (.tip 30 34)
                        (.split 31 ⟨646116,864943,0,0⟩
                          (.split 32 ⟨0,859601,513519,0⟩ .leaf .leaf (.tip 33 34) .leaf)
                          (.split 32 ⟨0,859601,513519,0⟩ .leaf .leaf (.tip 28 26) .leaf) .leaf .leaf) .leaf .leaf)) .leaf)
                  (.split 34 ⟨642236,814355,0,795817⟩
                    (.split 35 ⟨0,847324,524102,0⟩ .leaf (.tip 36 26) (.tip 36 26) .leaf) .leaf .leaf
                    (.split 17 ⟨671571,745903,0,0⟩
                      (.split 35 ⟨0,847324,524102,0⟩ .leaf (.tip 37 52)
                        (.split 37 ⟨666891,840492,0,0⟩
                          (.split 37 ⟨664551,842832,0,0⟩
                            (.split 38 ⟨647763,821583,0,788210⟩ .leaf .leaf .leaf
                              (.split 22 ⟨0,851890,520103,0⟩ .leaf .leaf (.tip 39 52) .leaf)) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf) .leaf .leaf .leaf)) .leaf .leaf)) .leaf))
          (.split 40 ⟨577803,855509,0,829767⟩
            (.split 41 ⟨0,898327,0,835330⟩ .leaf .leaf .leaf (.tip 42 26))
            (.split 11 ⟨591417,749962,0,859564⟩ .leaf .leaf .leaf (.tip 36 26)) .leaf
            (.split 29 ⟨633695,870533,0,0⟩
              (.split 43 ⟨0,896271,449532,0⟩ .leaf
                (.split 26 ⟨613003,859446,0,797325⟩ .leaf .leaf .leaf (.tip 44 26))
                (.split 45 ⟨602379,896015,0,773818⟩ (.tip 42 26) (.tip 46 26) .leaf
                  (.split 47 ⟨629743,887434,0,0⟩
                    (.split 9 ⟨0,921687,401540,0⟩ .leaf
                      (.split 9 ⟨0,921158,402069,0⟩ .leaf (.tip 44 26) .leaf .leaf) .leaf .leaf) .leaf .leaf .leaf)) .leaf)
              (.split 23 ⟨655148,858547,0,0⟩ (.tip 36 26) (.tip 39 52) .leaf .leaf) .leaf .leaf)) .leaf)
        (.split 41 ⟨0,898327,0,835330⟩ .leaf
          (.split 48 ⟨576735,841189,0,842147⟩ .leaf .leaf .leaf
            (.split 29 ⟨633695,870533,0,0⟩ .leaf .leaf .leaf .leaf)) .leaf
          (.split 49 ⟨565201,933425,0,0⟩
            (.split 50 ⟨0,958117,0,727643⟩ .leaf .leaf .leaf .leaf)
            (.split 29 ⟨633695,870533,0,0⟩
              (.split 45 ⟨602379,896015,0,773818⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf)) .leaf) .leaf)
    (.split 51 ⟨747013,0,743362,0⟩
      (.split 2 ⟨0,0,624640,755278⟩ .leaf .leaf .leaf
        (.split 5 ⟨0,593221,862589,0⟩ .leaf .leaf
          (.split 52 ⟨0,675113,780786,0⟩ .leaf
            (.split 53 ⟨0,0,762419,691317⟩ .leaf .leaf .leaf .leaf)
            (.split 54 ⟨732537,0,0,685460⟩ (.tip 55 34) .leaf .leaf .leaf) .leaf) .leaf)) .leaf
      (.split 54 ⟨732537,0,0,685460⟩
        (.split 4 ⟨0,0,596897,787366⟩ .leaf .leaf .leaf (.tip 56 26)) .leaf .leaf
        (.split 57 ⟨885727,592686,0,0⟩
          (.split 58 ⟨835236,678831,0,0⟩
            (.split 59 ⟨798545,0,715144,0⟩
              (.split 60 ⟨707586,709919,0,0⟩ .leaf
                (.split 61 ⟨750366,610001,0,677302⟩ .leaf .leaf .leaf
                  (.split 62 ⟨0,702613,729020,0⟩ .leaf (.tip 63 34) (.tip 64 34) .leaf)) .leaf .leaf) .leaf
              (.split 65 ⟨792666,704890,0,0⟩ .leaf
                (.split 66 ⟨825066,691394,0,0⟩
                  (.split 61 ⟨750366,610001,0,677302⟩ .leaf .leaf .leaf
                    (.split 67 ⟨810216,610001,702030,0⟩ .leaf .leaf
                      (.split 68 ⟨820056,699496,0,0⟩ .leaf .leaf .leaf .leaf) .leaf))
                  (.split 61 ⟨750366,610001,0,677302⟩ .leaf .leaf .leaf (.tip 69 34)) .leaf .leaf) .leaf .leaf) .leaf)
            (.split 70 ⟨818175,0,705592,0⟩ .leaf .leaf
              (.split 71 ⟨865566,668943,0,0⟩
                (.split 72 ⟨746228,0,0,681503⟩ .leaf .leaf .leaf
                  (.split 73 ⟨831786,610001,690752,0⟩ .leaf .leaf (.tip 74 26) .leaf))
                (.split 75 ⟨851106,610001,681732,0⟩ .leaf .leaf (.tip 74 26) .leaf) .leaf .leaf) .leaf) .leaf .leaf)
          (.split 76 ⟨885113,0,639952,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)) .leaf) .leaf .leaf)

private theorem checked :
    check rows weights 136999100 done proof ⟨1000000,1000000,1000000,1000000⟩ = true := by
  decide +kernel

theorem upper {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    weights.dot (levels n) ≤ 136999100 := by
  have hu := (Grid.initial hn hn14).point
  exact sound (valid hn hn14) (fun _ => finish (Grid.LastSix.both hn hn14)) hu checked

end Erdos699.Peaks.Eight.Clips.For1034
