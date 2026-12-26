module

public import Erdos699.FourteenEdgeLink
public import Erdos699.FourteenEdgeRows7
public import Erdos699.FourteenGcd11_14_21
public import Erdos699.FourteenGcd7_9_9
public import Erdos699.FourteenGcd9_14_27

/-!
# Edge bounds 181–186
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen.Rows

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

set_option exponentiation.threshold 1000000

private theorem edge181 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,13,638090,947249) :=
  holds_swap (holds_pair r181 hn hn14 numeric181 (common_one r181.seed rfl)
    947249 638090 (by decide +kernel))

private theorem edge182 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,815090,474683) :=
  holds_pair r182 hn hn14 numeric182 (common_one r182.seed rfl)
    815090 474683 (by decide +kernel)

private theorem edge183 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,5,836090,548729) :=
  holds_swap (holds_pair r183 hn hn14 numeric183 (common_from r183.seed Factors.f11_21_14 (by decide +kernel))
    548729 836090 (by decide +kernel))

private theorem edge184 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,13,888090,675449) :=
  holds_pair r184 hn hn14 numeric184 (common_from r184.seed Factors.f7_9_9 (by decide +kernel))
    888090 675449 (by decide +kernel)

private theorem edge185 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,5,600090,884278) :=
  holds_swap (holds_pair r185 hn hn14 numeric185 (common_from r185.seed Factors.f14_9_27 (by decide +kernel))
    884278 600090 (by decide +kernel))

private theorem edge186 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,13,634090,947580) :=
  holds_swap (holds_pair r186 hn hn14 numeric186 (common_one r186.seed rfl)
    947580 634090 (by decide +kernel))

theorem block7 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    Holds n [
  (3,13,638090,947249),
  (3,11,815090,474683),
  (3,5,836090,548729),
  (3,13,888090,675449),
  (3,5,600090,884278),
  (3,13,634090,947580)] :=
  (holds_cons (edge181 hn hn14)
    (holds_cons (edge182 hn hn14)
    (holds_cons (edge183 hn hn14)
    (holds_cons (edge184 hn hn14)
    (holds_cons (edge185 hn hn14)
    (holds_cons (edge186 hn hn14)
    holds_nil))))))

end Erdos699.Peaks.Fourteen.Rows
