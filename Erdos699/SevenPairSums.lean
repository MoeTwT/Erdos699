module

public import Erdos699.SevenJetCaps58
public import Erdos699.SevenRatioFive
public import Erdos699.SevenRatioMore
public import Erdos699.SevenRatioGap

/-!
# Pair sums for the seventh column

The 2–3 tree uses six bounds obtained from factorial ratios.
The two trees involving 5 need only ordinary Padé estimates.
The same list of edges is reused for the ordered triples (1,0,3)
and (0,3,1).
-/

@[expose] public section
namespace Erdos699.Seven
open Peaks Peaks.CapTree

set_option exponentiation.threshold 7000000
set_option maxRecDepth 100000
set_option maxHeartbeats 35000000

def ratioEdges : List Edge :=
  [(5,1727,3,1792), (5,1685,3,1798), (5,1671,3,1819),
   (3,1768,2,2007), (3,1756,2,2039), (3,2303,2,1407),
   (3,2175,2,1613), (3,1739,2,2134), (3,1686,2,2176), (3,1522,2,2232)]

theorem ratio_edges_ok {n : ℕ} (hn : 2^524288 ≤ n) :
    ∀ e ∈ ratioEdges, holds (Ten.level n 7) e := by
  intro e he
  simp only [ratioEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ratio53a hn
  · exact ratio53b hn
  · exact ratio53c hn
  · exact ratio32a hn
  · exact ratio32b hn
  · exact ratio_1407_2303 hn
  · exact ratio_1613_2175 hn
  · exact ratio_2134_1739 hn
  · exact ratio_2176_1686 hn
  · exact ratio_2232_1522 hn

private def w23 : ℕ → ℕ
  | 2 => 1
  | 3 => 1
  | _ => 0

private def tree23 : Tree :=
  (.split 40 (.split 45 (.split 46 .leaf .leaf) (.split 44 .leaf .leaf)) (.split 43 (.split 21 .leaf .leaf) (.split 42 .leaf .leaf)))

private theorem check23 :
    check ((jetRows58.map Ten.edge ++ ratioEdges).map (scaleEdge w23))
      3922 (starting w23) tree23 = true := by decide +kernel

private def w25 : ℕ → ℕ
  | 2 => 1
  | 3 => 0
  | _ => 1

private def tree25 : Tree :=
  (.split 5 (.split 1 .leaf .leaf) (.split 18 (.split 13 .leaf .leaf) (.split 20 .leaf .leaf)))

private theorem check25 :
    check ((jetRows58.map Ten.edge ++ ratioEdges).map (scaleEdge w25))
      3922 (starting w25) tree25 = true := by decide +kernel

private def w35 : ℕ → ℕ
  | 2 => 0
  | 3 => 1
  | _ => 1

private def tree35 : Tree :=
  (.split 25 (.split 23 .leaf .leaf) (.split 32 .leaf .leaf))

private theorem check35 :
    check ((jetRows58.map Ten.edge ++ ratioEdges).map (scaleEdge w35))
      3922 (starting w35) tree35 = true := by decide +kernel

theorem pair_sums {n : ℕ} (hn : 2^524288 ≤ n) :
    Ten.level n 7 2 + Ten.level n 7 3 ≤ 3922 ∧
    Ten.level n 7 2 + Ten.level n 7 5 ≤ 3922 ∧
    Ten.level n 7 3 + Ten.level n 7 5 ≤ 3922 := by
  have h23 := checked_weight hn w23 jet_rows58_ok (ratio_edges_ok hn) tree23 check23
  have h25 := checked_weight hn w25 jet_rows58_ok (ratio_edges_ok hn) tree25 check25
  have h35 := checked_weight hn w35 jet_rows58_ok (ratio_edges_ok hn) tree35 check35
  simpa only [w23, w25, w35, Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
    using And.intro h23 (And.intro h25 h35)

end Erdos699.Seven
