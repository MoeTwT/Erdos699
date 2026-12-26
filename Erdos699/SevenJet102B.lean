module

public import Erdos699.SevenJet102BB2
import Erdos699.SevenJetDense
import Erdos699.SevenJetProduct

/-!
# Interpolation of degree 481 for peak positions 1, 0, 2

The coordinate lines contribute degree 336. Each of the two remaining
polynomials has degree 145. A cubic combination is positive throughout
the nonnegative quadrant.
-/

@[expose] public section
namespace Erdos699.Seven
open Jet Peaks Peaks.Slots

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000

private def localCheck (M : Jet.Model) (R : List Jet.Term) (s t : ℕ) : Bool :=
  Jet.Signed.valid M.terms R s (t+8-s) (m102B (s+t) - M.fixed s t)

private theorem checks (M : Jet.Model) (R : List Jet.Term) : Jet.Signed.check M R m102B =
    ((localCheck M R 0 0 && (localCheck M R 0 1 && (localCheck M R 0 2 && (localCheck M R 0 3 && (localCheck M R 0 4 && (localCheck M R 0 5 && (localCheck M R 0 6 && true))))))) &&
    ((localCheck M R 1 0 && (localCheck M R 1 1 && (localCheck M R 1 2 && (localCheck M R 1 3 && (localCheck M R 1 4 && (localCheck M R 1 5 && true)))))) &&
    ((localCheck M R 2 0 && (localCheck M R 2 1 && (localCheck M R 2 2 && (localCheck M R 2 3 && (localCheck M R 2 4 && true))))) &&
    ((localCheck M R 3 0 && (localCheck M R 3 1 && (localCheck M R 3 2 && (localCheck M R 3 3 && true)))) &&
    ((localCheck M R 4 0 && (localCheck M R 4 1 && (localCheck M R 4 2 && true))) &&
    ((localCheck M R 5 0 && (localCheck M R 5 1 && true)) &&
    ((localCheck M R 6 0 && true) &&
    true))))))) := by
  rfl

private theorem pointA00 : localCheck model102BA (Pack.terms neg102BA) 0 0 = true := by
  apply Dense.valid_of_dense (s:=0) (t:=0) (r:=40) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA00

private theorem pointA01 : localCheck model102BA (Pack.terms neg102BA) 0 1 = true := by
  apply Dense.valid_of_dense (s:=0) (t:=1) (r:=15) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA01

private theorem pointA02 : localCheck model102BA (Pack.terms neg102BA) 0 2 = true := by
  apply Dense.valid_of_dense (s:=0) (t:=2) (r:=14) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA02

private theorem pointA03 : localCheck model102BA (Pack.terms neg102BA) 0 3 = true := by
  apply Dense.valid_of_dense (s:=0) (t:=3) (r:=37) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA03

private theorem pointA04 : localCheck model102BA (Pack.terms neg102BA) 0 4 = true := by
  apply Dense.valid_of_dense (s:=0) (t:=4) (r:=26) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA04

private theorem pointA05 : localCheck model102BA (Pack.terms neg102BA) 0 5 = true := by
  apply Dense.valid_of_dense (s:=0) (t:=5) (r:=10) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA05

private theorem pointA06 : localCheck model102BA (Pack.terms neg102BA) 0 6 = true := by rfl

private theorem pointA10 : localCheck model102BA (Pack.terms neg102BA) 1 0 = true := by
  apply Dense.valid_of_dense (s:=1) (t:=0) (r:=15) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA10

private theorem pointA11 : localCheck model102BA (Pack.terms neg102BA) 1 1 = true := by
  apply Dense.valid_of_dense (s:=1) (t:=1) (r:=16) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA11

private theorem pointA12 : localCheck model102BA (Pack.terms neg102BA) 1 2 = true := by
  apply Dense.valid_of_dense (s:=1) (t:=2) (r:=35) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA12

private theorem pointA13 : localCheck model102BA (Pack.terms neg102BA) 1 3 = true := by
  apply Dense.valid_of_dense (s:=1) (t:=3) (r:=32) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA13

private theorem pointA14 : localCheck model102BA (Pack.terms neg102BA) 1 4 = true := by
  apply Dense.valid_of_dense (s:=1) (t:=4) (r:=29) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA14

private theorem pointA15 : localCheck model102BA (Pack.terms neg102BA) 1 5 = true := by
  apply Dense.valid_of_dense (s:=1) (t:=5) (r:=17) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA15

private theorem pointA20 : localCheck model102BA (Pack.terms neg102BA) 2 0 = true := by
  apply Dense.valid_of_dense (s:=2) (t:=0) (r:=14) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA20

private theorem pointA21 : localCheck model102BA (Pack.terms neg102BA) 2 1 = true := by
  apply Dense.valid_of_dense (s:=2) (t:=1) (r:=35) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA21

private theorem pointA22 : localCheck model102BA (Pack.terms neg102BA) 2 2 = true := by
  apply Dense.valid_of_dense (s:=2) (t:=2) (r:=28) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA22

private theorem pointA23 : localCheck model102BA (Pack.terms neg102BA) 2 3 = true := by
  apply Dense.valid_of_dense (s:=2) (t:=3) (r:=33) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA23

private theorem pointA24 : localCheck model102BA (Pack.terms neg102BA) 2 4 = true := by
  apply Dense.valid_of_dense (s:=2) (t:=4) (r:=34) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA24

private theorem pointA30 : localCheck model102BA (Pack.terms neg102BA) 3 0 = true := by
  apply Dense.valid_of_dense (s:=3) (t:=0) (r:=37) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA30

private theorem pointA31 : localCheck model102BA (Pack.terms neg102BA) 3 1 = true := by
  apply Dense.valid_of_dense (s:=3) (t:=1) (r:=32) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA31

private theorem pointA32 : localCheck model102BA (Pack.terms neg102BA) 3 2 = true := by
  apply Dense.valid_of_dense (s:=3) (t:=2) (r:=33) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA32

private theorem pointA33 : localCheck model102BA (Pack.terms neg102BA) 3 3 = true := by
  apply Dense.valid_of_dense (s:=3) (t:=3) (r:=42) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA33

private theorem pointA40 : localCheck model102BA (Pack.terms neg102BA) 4 0 = true := by
  apply Dense.valid_of_dense (s:=4) (t:=0) (r:=26) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA40

private theorem pointA41 : localCheck model102BA (Pack.terms neg102BA) 4 1 = true := by
  apply Dense.valid_of_dense (s:=4) (t:=1) (r:=29) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA41

private theorem pointA42 : localCheck model102BA (Pack.terms neg102BA) 4 2 = true := by
  apply Dense.valid_of_dense (s:=4) (t:=2) (r:=34) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA42

private theorem pointA50 : localCheck model102BA (Pack.terms neg102BA) 5 0 = true := by
  apply Dense.valid_of_dense (s:=5) (t:=0) (r:=10) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA50

private theorem pointA51 : localCheck model102BA (Pack.terms neg102BA) 5 1 = true := by
  apply Dense.valid_of_dense (s:=5) (t:=1) (r:=17) degreePos102BA degreeNeg102BA bound102BA
    (by decide) (by decide)
  exact yA51

private theorem pointA60 : localCheck model102BA (Pack.terms neg102BA) 6 0 = true := by rfl

private theorem checked102BA : Signed.check model102BA (Pack.terms neg102BA) m102B = true := by
  rw [checks,
    pointA00, pointA01, pointA02, pointA03, pointA04, pointA05, pointA06,
    pointA10, pointA11, pointA12, pointA13, pointA14, pointA15,
    pointA20, pointA21, pointA22, pointA23, pointA24,
    pointA30, pointA31, pointA32, pointA33,
    pointA40, pointA41, pointA42,
    pointA50, pointA51,
    pointA60]
  rfl

private theorem pointB00 : localCheck model102BB (Pack.terms neg102BB) 0 0 = true := by
  apply Dense.valid_of_dense (s:=0) (t:=0) (r:=40) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB00

private theorem pointB01 : localCheck model102BB (Pack.terms neg102BB) 0 1 = true := by
  apply Dense.valid_of_dense (s:=0) (t:=1) (r:=15) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB01

private theorem pointB02 : localCheck model102BB (Pack.terms neg102BB) 0 2 = true := by
  apply Dense.valid_of_dense (s:=0) (t:=2) (r:=14) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB02

private theorem pointB03 : localCheck model102BB (Pack.terms neg102BB) 0 3 = true := by
  apply Dense.valid_of_dense (s:=0) (t:=3) (r:=37) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB03

private theorem pointB04 : localCheck model102BB (Pack.terms neg102BB) 0 4 = true := by
  apply Dense.valid_of_dense (s:=0) (t:=4) (r:=26) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB04

private theorem pointB05 : localCheck model102BB (Pack.terms neg102BB) 0 5 = true := by
  apply Dense.valid_of_dense (s:=0) (t:=5) (r:=10) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB05

private theorem pointB06 : localCheck model102BB (Pack.terms neg102BB) 0 6 = true := by rfl

private theorem pointB10 : localCheck model102BB (Pack.terms neg102BB) 1 0 = true := by
  apply Dense.valid_of_dense (s:=1) (t:=0) (r:=15) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB10

private theorem pointB11 : localCheck model102BB (Pack.terms neg102BB) 1 1 = true := by
  apply Dense.valid_of_dense (s:=1) (t:=1) (r:=16) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB11

private theorem pointB12 : localCheck model102BB (Pack.terms neg102BB) 1 2 = true := by
  apply Dense.valid_of_dense (s:=1) (t:=2) (r:=35) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB12

private theorem pointB13 : localCheck model102BB (Pack.terms neg102BB) 1 3 = true := by
  apply Dense.valid_of_dense (s:=1) (t:=3) (r:=32) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB13

private theorem pointB14 : localCheck model102BB (Pack.terms neg102BB) 1 4 = true := by
  apply Dense.valid_of_dense (s:=1) (t:=4) (r:=29) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB14

private theorem pointB15 : localCheck model102BB (Pack.terms neg102BB) 1 5 = true := by
  apply Dense.valid_of_dense (s:=1) (t:=5) (r:=17) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB15

private theorem pointB20 : localCheck model102BB (Pack.terms neg102BB) 2 0 = true := by
  apply Dense.valid_of_dense (s:=2) (t:=0) (r:=14) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB20

private theorem pointB21 : localCheck model102BB (Pack.terms neg102BB) 2 1 = true := by
  apply Dense.valid_of_dense (s:=2) (t:=1) (r:=35) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB21

private theorem pointB22 : localCheck model102BB (Pack.terms neg102BB) 2 2 = true := by
  apply Dense.valid_of_dense (s:=2) (t:=2) (r:=28) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB22

private theorem pointB23 : localCheck model102BB (Pack.terms neg102BB) 2 3 = true := by
  apply Dense.valid_of_dense (s:=2) (t:=3) (r:=33) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB23

private theorem pointB24 : localCheck model102BB (Pack.terms neg102BB) 2 4 = true := by
  apply Dense.valid_of_dense (s:=2) (t:=4) (r:=34) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB24

private theorem pointB30 : localCheck model102BB (Pack.terms neg102BB) 3 0 = true := by
  apply Dense.valid_of_dense (s:=3) (t:=0) (r:=37) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB30

private theorem pointB31 : localCheck model102BB (Pack.terms neg102BB) 3 1 = true := by
  apply Dense.valid_of_dense (s:=3) (t:=1) (r:=32) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB31

private theorem pointB32 : localCheck model102BB (Pack.terms neg102BB) 3 2 = true := by
  apply Dense.valid_of_dense (s:=3) (t:=2) (r:=33) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB32

private theorem pointB33 : localCheck model102BB (Pack.terms neg102BB) 3 3 = true := by
  apply Dense.valid_of_dense (s:=3) (t:=3) (r:=42) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB33

private theorem pointB40 : localCheck model102BB (Pack.terms neg102BB) 4 0 = true := by
  apply Dense.valid_of_dense (s:=4) (t:=0) (r:=26) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB40

private theorem pointB41 : localCheck model102BB (Pack.terms neg102BB) 4 1 = true := by
  apply Dense.valid_of_dense (s:=4) (t:=1) (r:=29) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB41

private theorem pointB42 : localCheck model102BB (Pack.terms neg102BB) 4 2 = true := by
  apply Dense.valid_of_dense (s:=4) (t:=2) (r:=34) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB42

private theorem pointB50 : localCheck model102BB (Pack.terms neg102BB) 5 0 = true := by
  apply Dense.valid_of_dense (s:=5) (t:=0) (r:=10) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB50

private theorem pointB51 : localCheck model102BB (Pack.terms neg102BB) 5 1 = true := by
  apply Dense.valid_of_dense (s:=5) (t:=1) (r:=17) degreePos102BB degreeNeg102BB bound102BB
    (by decide) (by decide)
  exact yB51

private theorem pointB60 : localCheck model102BB (Pack.terms neg102BB) 6 0 = true := by rfl

private theorem checked102BB : Signed.check model102BB (Pack.terms neg102BB) m102B = true := by
  rw [checks,
    pointB00, pointB01, pointB02, pointB03, pointB04, pointB05, pointB06,
    pointB10, pointB11, pointB12, pointB13, pointB14, pointB15,
    pointB20, pointB21, pointB22, pointB23, pointB24,
    pointB30, pointB31, pointB32, pointB33,
    pointB40, pointB41, pointB42,
    pointB50, pointB51,
    pointB60]
  rfl

private noncomputable def combo102B : Combo.Grid := Combo.linearCombination pos102BA neg102BA pos102BB neg102BB
    [(0, 0, 9090), (0, 1, 548734), (0, 2, -1048576), (0, 3, 431079), (1, 0, -548734), (1, 1, -154054), (1, 2, -181960), (2, 0, 24871), (2, 1, 7155), (3, 0, 342)] [(0, 0, -18112), (0, 1, -144899), (0, 2, 168754), (0, 3, -65183), (1, 0, -144899), (1, 1, -17704), (1, 2, 19505), (2, 0, -12273), (2, 1, -2392), (3, 0, -209)]

private theorem sign0 : Combo.rowBlock combo102B 0 6 = true := by
  decide +kernel

private theorem sign6 : Combo.rowBlock combo102B 6 6 = true := by
  decide +kernel

private theorem sign12 : Combo.rowBlock combo102B 12 6 = true := by
  decide +kernel

private theorem sign18 : Combo.rowBlock combo102B 18 6 = true := by
  decide +kernel

private theorem sign24 : Combo.rowBlock combo102B 24 6 = true := by
  decide +kernel

private theorem sign30 : Combo.rowBlock combo102B 30 6 = true := by
  decide +kernel

private theorem sign36 : Combo.rowBlock combo102B 36 6 = true := by
  decide +kernel

private theorem sign42 : Combo.rowBlock combo102B 42 6 = true := by
  decide +kernel

private theorem sign48 : Combo.rowBlock combo102B 48 6 = true := by
  decide +kernel

private theorem sign54 : Combo.rowBlock combo102B 54 6 = true := by
  decide +kernel

private theorem sign60 : Combo.rowBlock combo102B 60 6 = true := by
  decide +kernel

private theorem sign66 : Combo.rowBlock combo102B 66 6 = true := by
  decide +kernel

private theorem sign72 : Combo.rowBlock combo102B 72 6 = true := by
  decide +kernel

private theorem sign78 : Combo.rowBlock combo102B 78 6 = true := by
  decide +kernel

private theorem sign84 : Combo.rowBlock combo102B 84 6 = true := by
  decide +kernel

private theorem sign90 : Combo.rowBlock combo102B 90 6 = true := by
  decide +kernel

private theorem sign96 : Combo.rowBlock combo102B 96 6 = true := by
  decide +kernel

private theorem sign102 : Combo.rowBlock combo102B 102 6 = true := by
  decide +kernel

private theorem sign108 : Combo.rowBlock combo102B 108 6 = true := by
  decide +kernel

private theorem sign114 : Combo.rowBlock combo102B 114 6 = true := by
  decide +kernel

private theorem sign120 : Combo.rowBlock combo102B 120 6 = true := by
  decide +kernel

private theorem sign126 : Combo.rowBlock combo102B 126 6 = true := by
  decide +kernel

private theorem sign132 : Combo.rowBlock combo102B 132 6 = true := by
  decide +kernel

private theorem sign138 : Combo.rowBlock combo102B 138 6 = true := by
  decide +kernel

private theorem sign144 : Combo.rowBlock combo102B 144 6 = true := by
  decide +kernel

private theorem positive102B : Combo.checkProduct pos102BA neg102BA pos102BB neg102BB
    [(0, 0, 9090), (0, 1, 548734), (0, 2, -1048576), (0, 3, 431079), (1, 0, -548734), (1, 1, -154054), (1, 2, -181960), (2, 0, 24871), (2, 1, 7155), (3, 0, 342)] [(0, 0, -18112), (0, 1, -144899), (0, 2, 168754), (0, 3, -65183), (1, 0, -144899), (1, 1, -17704), (1, 2, 19505), (2, 0, -12273), (2, 1, -2392), (3, 0, -209)] = true := by
  apply Combo.checkProduct_of_rows
  · decide +kernel
  · refine Combo.nonnegRows_first 6 sign0 ?_
    refine Combo.nonnegRows_continue 6 6 sign6 ?_
    refine Combo.nonnegRows_continue 12 6 sign12 ?_
    refine Combo.nonnegRows_continue 18 6 sign18 ?_
    refine Combo.nonnegRows_continue 24 6 sign24 ?_
    refine Combo.nonnegRows_continue 30 6 sign30 ?_
    refine Combo.nonnegRows_continue 36 6 sign36 ?_
    refine Combo.nonnegRows_continue 42 6 sign42 ?_
    refine Combo.nonnegRows_continue 48 6 sign48 ?_
    refine Combo.nonnegRows_continue 54 6 sign54 ?_
    refine Combo.nonnegRows_continue 60 6 sign60 ?_
    refine Combo.nonnegRows_continue 66 6 sign66 ?_
    refine Combo.nonnegRows_continue 72 6 sign72 ?_
    refine Combo.nonnegRows_continue 78 6 sign78 ?_
    refine Combo.nonnegRows_continue 84 6 sign84 ?_
    refine Combo.nonnegRows_continue 90 6 sign90 ?_
    refine Combo.nonnegRows_continue 96 6 sign96 ?_
    refine Combo.nonnegRows_continue 102 6 sign102 ?_
    refine Combo.nonnegRows_continue 108 6 sign108 ?_
    refine Combo.nonnegRows_continue 114 6 sign114 ?_
    refine Combo.nonnegRows_continue 120 6 sign120 ?_
    refine Combo.nonnegRows_continue 126 6 sign126 ?_
    refine Combo.nonnegRows_continue 132 6 sign132 ?_
    refine Combo.nonnegRows_continue 138 6 sign138 ?_
    refine Combo.nonnegRows_continue 144 6 sign144 ?_
    decide +kernel

theorem poly102B {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 7 ≤ q ∧ q ∣ Nat.gcd (n.choose 7) (n.choose j)) :
    ∃ F : ℕ, 0 < F ∧ F ≤ 2^5868 * n^481 ∧
      ∀ p t : ℕ, p.Prime → 7 ≤ p → t < 7 → top n 7 p ∣ n-t →
        m102B t * depth n 7 p ≤ F.factorization p + (7^180 : ℕ).factorization p := by
  have h := Combo.nonzero_of_product positive102B (j-8) (n-j-j)
  rw [← Signed.value_horner, ← Signed.value_horner,
    Nat.sub_add_cancel (by omega : 8 ≤ j),
    show n-j-j+8 = n-j+8-j by omega] at h
  rcases h with hp | hp
  · exact Signed.witness (M:=model102BA) (R:=Pack.terms neg102BA) (m:=m102B) (D:=481)
      (B:=5868) (b:=180) (by decide +kernel) degreePos102BA degreeNeg102BA weight102BA
      hp (by decide +kernel) checked102BA hij hj hbad (Or.inr rfl)
  · exact Signed.witness (M:=model102BB) (R:=Pack.terms neg102BB) (m:=m102B) (D:=481)
      (B:=5868) (b:=180) (by decide +kernel) degreePos102BB degreeNeg102BB weight102BB
      hp (by decide +kernel) checked102BB hij hj hbad (Or.inr rfl)

end Erdos699.Seven
