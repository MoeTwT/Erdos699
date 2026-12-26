module

public import Erdos699.NineWeight
public import Erdos699.FourteenEdgeLink
public import Erdos699.NineEnvelopeRows
public import Erdos699.FourteenGcd11_14_21
public import Erdos699.FourteenGcd11_16_20
public import Erdos699.FourteenGcd1_2_2
public import Erdos699.FourteenGcd3_4_9
public import Erdos699.FourteenGcd3_9_11
public import Erdos699.FourteenGcd5_6_15
public import Erdos699.FourteenGcd5_8_10
public import Erdos699.FourteenGcd6_19_21
public import Erdos699.FourteenGcd7_10_16
public import Erdos699.FourteenGcd7_9_9
public import Erdos699.FourteenGcd9_14_27
public import Erdos699.FourteenGcd9_16_16

/-!
# The four lower exponents in column nine have sum at most 3.025
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Envelope

open Fourteen

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1000000000

def baseEdges : List Edge := [
  (5,7,590080,817543),
  (2,7,638080,917002),
  (3,5,886080,525412),
  (5,7,718080,742313),
  (5,7,918080,598910),
  (3,5,670080,819015),
  (5,7,438080,936068),
  (2,3,670080,842880),
  (3,5,598080,884654),
  (2,3,710080,716066),
  (3,5,734080,735858),
  (3,5,606080,883323),
  (3,5,838080,546312),
  (5,7,542080,876320),
  (3,5,782080,664328),
  (5,7,646080,762314),
  (5,7,630080,771696),
  (3,7,910080,907372),
  (3,5,926080,454504),
  (3,5,910080,516805),
  (2,3,654080,925799),
  (2,7,734080,696629),
  (2,7,646080,902862),
  (5,7,766080,707421),
  (2,5,766080,784344),
  (2,5,670080,900076),
  (2,5,710080,829823),
  (2,5,894080,685475),
  (2,5,830080,707265),
  (2,5,790080,749530),
  (2,5,942080,604985),
  (2,5,910080,657630)]

private def baseTree : Tree :=
  (.split 9 (.split 10 (.split 3 (.split 0 (.split 1 .leaf .leaf) .leaf)
    (.split 11 (.split 4 .leaf .leaf) (.split 5 .leaf .leaf)))
    (.split 12 (.split 0 (.split 1 (.split 6 .leaf .leaf) (.split 13 .leaf .leaf))
    (.split 14 (.split 15 .leaf .leaf) (.split 16 .leaf .leaf)))
    (.split 17 (.split 1 (.split 6 .leaf (.split 2 .leaf .leaf))
    (.split 7 (.split 2 .leaf .leaf) .leaf))
    (.split 18 (.split 7 (.split 2 .leaf (.split 19 .leaf .leaf)) .leaf)
    (.split 20 .leaf .leaf)))))
    (.split 21 (.split 3 (.split 0 (.split 22 .leaf .leaf) .leaf)
    (.split 8 (.split 4 .leaf .leaf) (.split 5 (.split 23 .leaf .leaf) .leaf)))
    (.split 24 (.split 8 (.split 25 .leaf .leaf) (.split 26 .leaf .leaf))
    (.split 27 (.split 28 (.split 29 .leaf .leaf) .leaf)
    (.split 30 (.split 31 .leaf .leaf) .leaf)))))

private theorem edge1 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,7,590080,817543) :=
  holds_pair r1 hn hn14 numeric1 (common_from r1.seed Factors.f5_10_8 (by decide +kernel))
    590080 817543 (by decide +kernel)

private theorem edge2 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,7,638080,917002) :=
  holds_swap (holds_pair r2 hn hn14 numeric2 (common_from r2.seed Factors.f7_9_9 (by decide +kernel))
    917002 638080 (by decide +kernel))

private theorem edge3 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,5,886080,525412) :=
  holds_swap (holds_pair r3 hn hn14 numeric3 (common_one r3.seed rfl)
    525412 886080 (by decide +kernel))

private theorem edge4 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,7,718080,742313) :=
  holds_pair r4 hn hn14 numeric4 (common_from r4.seed Factors.f11_16_20 (by decide +kernel))
    718080 742313 (by decide +kernel)

private theorem edge5 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,7,918080,598910) :=
  holds_pair r5 hn hn14 numeric5 (common_from r5.seed Factors.f4_3_9 (by decide +kernel))
    918080 598910 (by decide +kernel)

private theorem edge6 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,5,670080,819015) :=
  holds_swap (holds_pair r6 hn hn14 numeric6 (common_one r6.seed rfl)
    819015 670080 (by decide +kernel))

private theorem edge7 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,7,438080,936068) :=
  holds_pair r7 hn hn14 numeric7 (common_from r7.seed Factors.f5_15_6 (by decide +kernel))
    438080 936068 (by decide +kernel)

private theorem edge8 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,3,670080,842880) :=
  holds_swap (holds_pair r8 hn hn14 numeric8 (common_from r8.seed Factors.f5_8_10 (by decide +kernel))
    842880 670080 (by decide +kernel))

private theorem edge9 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,5,598080,884654) :=
  holds_swap (holds_pair r9 hn hn14 numeric9 (common_from r9.seed Factors.f14_9_27 (by decide +kernel))
    884654 598080 (by decide +kernel))

private theorem edge10 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,3,710080,716066) :=
  holds_swap (holds_pair r10 hn hn14 numeric10 (common_from r10.seed Factors.f1_2_2 (by decide +kernel))
    716066 710080 (by decide +kernel))

private theorem edge11 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,5,734080,735858) :=
  holds_swap (holds_pair r11 hn hn14 numeric11 (common_one r11.seed rfl)
    735858 734080 (by decide +kernel))

private theorem edge12 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,5,606080,883323) :=
  holds_swap (holds_pair r12 hn hn14 numeric12 (common_from r12.seed Factors.f14_9_27 (by decide +kernel))
    883323 606080 (by decide +kernel))

private theorem edge13 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,5,838080,546312) :=
  holds_swap (holds_pair r13 hn hn14 numeric13 (common_from r13.seed Factors.f11_21_14 (by decide +kernel))
    546312 838080 (by decide +kernel))

private theorem edge14 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,7,542080,876320) :=
  holds_pair r14 hn hn14 numeric14 (common_from r14.seed Factors.f7_16_10 (by decide +kernel))
    542080 876320 (by decide +kernel)

private theorem edge15 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,5,782080,664328) :=
  holds_swap (holds_pair r15 hn hn14 numeric15 (common_from r15.seed Factors.f7_9_9 (by decide +kernel))
    664328 782080 (by decide +kernel))

private theorem edge16 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,7,646080,762314) :=
  holds_pair r16 hn hn14 numeric16 (common_from r16.seed Factors.f9_16_16 (by decide +kernel))
    646080 762314 (by decide +kernel)

private theorem edge17 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,7,630080,771696) :=
  holds_pair r17 hn hn14 numeric17 (common_from r17.seed Factors.f9_16_16 (by decide +kernel))
    630080 771696 (by decide +kernel)

private theorem edge18 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,7,910080,907372) :=
  holds_swap (holds_pair r18 hn hn14 numeric18 (common_from r18.seed Factors.f14_11_21 (by decide +kernel))
    907372 910080 (by decide +kernel))

private theorem edge19 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,5,926080,454504) :=
  holds_swap (holds_pair r19 hn hn14 numeric19 (common_one r19.seed rfl)
    454504 926080 (by decide +kernel))

private theorem edge20 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,5,910080,516805) :=
  holds_swap (holds_pair r20 hn hn14 numeric20 (common_one r20.seed rfl)
    516805 910080 (by decide +kernel))

private theorem edge21 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,3,654080,925799) :=
  holds_swap (holds_pair r21 hn hn14 numeric21 (common_from r21.seed Factors.f11_14_21 (by decide +kernel))
    925799 654080 (by decide +kernel))

private theorem edge22 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,7,734080,696629) :=
  holds_pair r22 hn hn14 numeric22 (common_from r22.seed Factors.f1_2_2 (by decide +kernel))
    734080 696629 (by decide +kernel)

private theorem edge23 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,7,646080,902862) :=
  holds_swap (holds_pair r23 hn hn14 numeric23 (common_from r23.seed Factors.f7_9_9 (by decide +kernel))
    902862 646080 (by decide +kernel))

private theorem edge24 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,7,766080,707421) :=
  holds_pair r24 hn hn14 numeric24 (common_from r24.seed Factors.f11_14_21 (by decide +kernel))
    766080 707421 (by decide +kernel)

private theorem edge25 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,766080,784344) :=
  holds_pair r25 hn hn14 numeric25 (common_from r25.seed Factors.f6_21_19 (by decide +kernel))
    766080 784344 (by decide +kernel)

private theorem edge26 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,670080,900076) :=
  holds_pair r26 hn hn14 numeric26 (common_one r26.seed rfl)
    670080 900076 (by decide +kernel)

private theorem edge27 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,710080,829823) :=
  holds_pair r27 hn hn14 numeric27 (common_from r27.seed Factors.f3_11_9 (by decide +kernel))
    710080 829823 (by decide +kernel)

private theorem edge28 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,894080,685475) :=
  holds_pair r28 hn hn14 numeric28 (common_one r28.seed rfl)
    894080 685475 (by decide +kernel)

private theorem edge29 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,830080,707265) :=
  holds_pair r29 hn hn14 numeric29 (common_from r29.seed Factors.f3_9_11 (by decide +kernel))
    830080 707265 (by decide +kernel)

private theorem edge30 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,790080,749530) :=
  holds_pair r30 hn hn14 numeric30 (common_from r30.seed Factors.f6_19_21 (by decide +kernel))
    790080 749530 (by decide +kernel)

private theorem edge31 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,942080,604985) :=
  holds_pair r31 hn hn14 numeric31 (common_one r31.seed rfl)
    942080 604985 (by decide +kernel)

private theorem edge32 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,910080,657630) :=
  holds_pair r32 hn hn14 numeric32 (common_one r32.seed rfl)
    910080 657630 (by decide +kernel)

private theorem verified {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : Holds n baseEdges :=
  (holds_cons (edge1 hn hn14)
    (holds_cons (edge2 hn hn14)
    (holds_cons (edge3 hn hn14)
    (holds_cons (edge4 hn hn14)
    (holds_cons (edge5 hn hn14)
    (holds_cons (edge6 hn hn14)
    (holds_cons (edge7 hn hn14)
    (holds_cons (edge8 hn hn14)
    (holds_cons (edge9 hn hn14)
    (holds_cons (edge10 hn hn14)
    (holds_cons (edge11 hn hn14)
    (holds_cons (edge12 hn hn14)
    (holds_cons (edge13 hn hn14)
    (holds_cons (edge14 hn hn14)
    (holds_cons (edge15 hn hn14)
    (holds_cons (edge16 hn hn14)
    (holds_cons (edge17 hn hn14)
    (holds_cons (edge18 hn hn14)
    (holds_cons (edge19 hn hn14)
    (holds_cons (edge20 hn hn14)
    (holds_cons (edge21 hn hn14)
    (holds_cons (edge22 hn hn14)
    (holds_cons (edge23 hn hn14)
    (holds_cons (edge24 hn hn14)
    (holds_cons (edge25 hn hn14)
    (holds_cons (edge26 hn hn14)
    (holds_cons (edge27 hn hn14)
    (holds_cons (edge28 hn hn14)
    (holds_cons (edge29 hn hn14)
    (holds_cons (edge30 hn hn14)
    (holds_cons (edge31 hn hn14)
    (holds_cons (edge32 hn hn14)
    holds_nil))))))))))))))))))))))))))))))))

open Slots Finset

private def budget (E : List Edge) : (ℕ → ℕ) → Tree → Bool
  | U, .leaf => decide (U 2 + U 3 + U 5 + U 7 ≤ 3025000)
  | U, .split i l r =>
    match E[i]? with
    | none => false
    | some (p,q,u,v) => budget E (tighten U p u) l && budget E (tighten U q v) r

private theorem walked {n : ℕ} {U : ℕ → ℕ} {E : List Edge} {c : Tree}
    (hE : Holds n E) (hU : ∀ p, Fourteen.level 1000000 n p ≤ U p)
    (h : budget E U c = true) :
    let L := Fourteen.level 1000000 n
    L 2 + L 3 + L 5 + L 7 ≤ 3025000 := by
  induction c generalizing U with
  | leaf =>
    simp only [budget, decide_eq_true_eq] at h
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hU 2) (hU 3)) (hU 5)) (hU 7)).trans h
  | split i l r ihl ihr =>
    have shrink {p u : ℕ} (hu : Fourteen.level 1000000 n p ≤ u)
        (q : ℕ) : Fourteen.level 1000000 n q ≤ tighten U p u q := by
      unfold tighten
      split
      · rename_i he
        subst q
        exact le_min (hU p) hu
      · exact hU q
    cases he : E[i]? with
    | none => simp [budget, he] at h
    | some e =>
      rcases e with ⟨p,q,u,v⟩
      simp only [budget, he, Bool.and_eq_true] at h
      rcases hE _ (List.mem_of_getElem? he) with hu | hv
      · exact ihl (shrink hu) h.1
      · exact ihr (shrink hv) h.2

private theorem computed : budget baseEdges (fun _ => 1000000) baseTree = true := by
  decide +kernel

/-- Enlarging the numerator interval can only raise the exponent of each prime. -/
private theorem compare {n p : ℕ} (hp : 0 < p) :
    low 9 1000000 n p ≤ Fourteen.level 1000000 n p := by
  refine (Nat.sub_le (levelAt 9 1000000 n p) 1).trans ?_
  apply Nat.clog_mono_right
  apply Nat.pow_le_pow_left
  apply Nat.pow_le_pow_right hp
  exact Finset.sup_le (fun s hs =>
    le_sup (f := fun t => (n-t).factorization p) (range_mono (by decide : 9 ≤ 14) hs))

theorem total_le {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    (levels n).sum ≤ 3025000 := by
  have hu := walked (verified hn hn14) (Fourteen.level_max hn14 1000000) computed
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (compare (p:=2) (by decide)) (compare (p:=3) (by decide)))
    (compare (p:=5) (by decide))) (compare (p:=7) (by decide))).trans hu

end Erdos699.Peaks.Nine.Envelope
