module

public import Erdos699.SevenJet021FData
import Erdos699.SevenJetSigned
import Erdos699.SevenJetDense
import Erdos699.SevenJet021F00
import Erdos699.SevenJet021F01
import Erdos699.SevenJet021F02
import Erdos699.SevenJet021F03
import Erdos699.SevenJet021F04
import Erdos699.SevenJet021F05
import Erdos699.SevenJet021F10
import Erdos699.SevenJet021F11
import Erdos699.SevenJet021F12
import Erdos699.SevenJet021F13
import Erdos699.SevenJet021F14
import Erdos699.SevenJet021F15
import Erdos699.SevenJet021F20
import Erdos699.SevenJet021F21
import Erdos699.SevenJet021F22
import Erdos699.SevenJet021F23
import Erdos699.SevenJet021F24
import Erdos699.SevenJet021F30
import Erdos699.SevenJet021F31
import Erdos699.SevenJet021F32
import Erdos699.SevenJet021F33
import Erdos699.SevenJet021F40
import Erdos699.SevenJet021F41
import Erdos699.SevenJet021F42
import Erdos699.SevenJet021F50
import Erdos699.SevenJet021F51

/-!
# Interpolation of degree 960 for peak positions 0, 2, 1

The coordinate lines contribute degree 714. The remaining polynomial
has degree 246 and a positive constant term in the shifted variables.
-/

@[expose] public section
namespace Erdos699.Seven
open Jet Peaks Peaks.Slots

set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

private def localCheck (M : Jet.Model) (R : List Jet.Term) (s t : ℕ) : Bool :=
  Jet.Signed.valid M.terms R s (t+8-s) (m021F (s+t) - M.fixed s t)

private theorem checks (M : Jet.Model) (R : List Jet.Term) : Jet.Signed.check M R m021F =
    ((localCheck M R 0 0 && (localCheck M R 0 1 && (localCheck M R 0 2 && (localCheck M R 0 3 && (localCheck M R 0 4 && (localCheck M R 0 5 && (localCheck M R 0 6 && true))))))) &&
    ((localCheck M R 1 0 && (localCheck M R 1 1 && (localCheck M R 1 2 && (localCheck M R 1 3 && (localCheck M R 1 4 && (localCheck M R 1 5 && true)))))) &&
    ((localCheck M R 2 0 && (localCheck M R 2 1 && (localCheck M R 2 2 && (localCheck M R 2 3 && (localCheck M R 2 4 && true))))) &&
    ((localCheck M R 3 0 && (localCheck M R 3 1 && (localCheck M R 3 2 && (localCheck M R 3 3 && true)))) &&
    ((localCheck M R 4 0 && (localCheck M R 4 1 && (localCheck M R 4 2 && true))) &&
    ((localCheck M R 5 0 && (localCheck M R 5 1 && true)) &&
    ((localCheck M R 6 0 && true) &&
    true))))))) := by
  rfl

private theorem point00 : localCheck model021F (Pack.terms []) 0 0 = true := by
  apply Dense.valid_of_dense (s:=0) (t:=0) (r:=56) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F00

private theorem point01 : localCheck model021F (Pack.terms []) 0 1 = true := by
  apply Dense.valid_of_dense (s:=0) (t:=1) (r:=35) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F01

private theorem point02 : localCheck model021F (Pack.terms []) 0 2 = true := by
  apply Dense.valid_of_dense (s:=0) (t:=2) (r:=25) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F02

private theorem point03 : localCheck model021F (Pack.terms []) 0 3 = true := by
  apply Dense.valid_of_dense (s:=0) (t:=3) (r:=64) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F03

private theorem point04 : localCheck model021F (Pack.terms []) 0 4 = true := by
  apply Dense.valid_of_dense (s:=0) (t:=4) (r:=48) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F04

private theorem point05 : localCheck model021F (Pack.terms []) 0 5 = true := by
  apply Dense.valid_of_dense (s:=0) (t:=5) (r:=16) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F05

private theorem point06 : localCheck model021F (Pack.terms []) 0 6 = true := by rfl

private theorem point10 : localCheck model021F (Pack.terms []) 1 0 = true := by
  apply Dense.valid_of_dense (s:=1) (t:=0) (r:=35) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F10

private theorem point11 : localCheck model021F (Pack.terms []) 1 1 = true := by
  apply Dense.valid_of_dense (s:=1) (t:=1) (r:=24) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F11

private theorem point12 : localCheck model021F (Pack.terms []) 1 2 = true := by
  apply Dense.valid_of_dense (s:=1) (t:=2) (r:=57) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F12

private theorem point13 : localCheck model021F (Pack.terms []) 1 3 = true := by
  apply Dense.valid_of_dense (s:=1) (t:=3) (r:=52) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F13

private theorem point14 : localCheck model021F (Pack.terms []) 1 4 = true := by
  apply Dense.valid_of_dense (s:=1) (t:=4) (r:=51) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F14

private theorem point15 : localCheck model021F (Pack.terms []) 1 5 = true := by
  apply Dense.valid_of_dense (s:=1) (t:=5) (r:=25) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F15

private theorem point20 : localCheck model021F (Pack.terms []) 2 0 = true := by
  apply Dense.valid_of_dense (s:=2) (t:=0) (r:=25) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F20

private theorem point21 : localCheck model021F (Pack.terms []) 2 1 = true := by
  apply Dense.valid_of_dense (s:=2) (t:=1) (r:=57) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F21

private theorem point22 : localCheck model021F (Pack.terms []) 2 2 = true := by
  apply Dense.valid_of_dense (s:=2) (t:=2) (r:=46) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F22

private theorem point23 : localCheck model021F (Pack.terms []) 2 3 = true := by
  apply Dense.valid_of_dense (s:=2) (t:=3) (r:=56) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F23

private theorem point24 : localCheck model021F (Pack.terms []) 2 4 = true := by
  apply Dense.valid_of_dense (s:=2) (t:=4) (r:=61) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F24

private theorem point30 : localCheck model021F (Pack.terms []) 3 0 = true := by
  apply Dense.valid_of_dense (s:=3) (t:=0) (r:=64) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F30

private theorem point31 : localCheck model021F (Pack.terms []) 3 1 = true := by
  apply Dense.valid_of_dense (s:=3) (t:=1) (r:=52) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F31

private theorem point32 : localCheck model021F (Pack.terms []) 3 2 = true := by
  apply Dense.valid_of_dense (s:=3) (t:=2) (r:=56) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F32

private theorem point33 : localCheck model021F (Pack.terms []) 3 3 = true := by
  apply Dense.valid_of_dense (s:=3) (t:=3) (r:=72) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F33

private theorem point40 : localCheck model021F (Pack.terms []) 4 0 = true := by
  apply Dense.valid_of_dense (s:=4) (t:=0) (r:=48) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F40

private theorem point41 : localCheck model021F (Pack.terms []) 4 1 = true := by
  apply Dense.valid_of_dense (s:=4) (t:=1) (r:=51) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F41

private theorem point42 : localCheck model021F (Pack.terms []) 4 2 = true := by
  apply Dense.valid_of_dense (s:=4) (t:=2) (r:=61) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F42

private theorem point50 : localCheck model021F (Pack.terms []) 5 0 = true := by
  apply Dense.valid_of_dense (s:=5) (t:=0) (r:=16) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F50

private theorem point51 : localCheck model021F (Pack.terms []) 5 1 = true := by
  apply Dense.valid_of_dense (s:=5) (t:=1) (r:=25) degree021F degreeZero021F bound021F
    (by decide) (by decide)
  exact packed021F51

private theorem point60 : localCheck model021F (Pack.terms []) 6 0 = true := by rfl

private theorem checked021F : Signed.check model021F (Pack.terms []) m021F = true := by
  rw [checks,
    point00, point01, point02, point03, point04, point05, point06,
    point10, point11, point12, point13, point14, point15,
    point20, point21, point22, point23, point24,
    point30, point31, point32, point33,
    point40, point41, point42,
    point50, point51,
    point60]
  rfl

theorem poly021F {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 7 ≤ q ∧ q ∣ Nat.gcd (n.choose 7) (n.choose j)) :
    ∃ F : ℕ, 0 < F ∧ F ≤ 2^16000 * n^960 ∧
      ∀ p t : ℕ, p.Prime → 7 ≤ p → t < 7 → top n 7 p ∣ n-t →
        m021F t * depth n 7 p ≤ F.factorization p + (7^344 : ℕ).factorization p := by
  have hp : (Pack.horner grid021F (j-8) (n-j-j) : ℤ) - Pack.horner [] (j-8) (n-j-j) ≠ 0 := by
    have hx := positive021F (j-8) (n-j-j)
    change (Pack.horner grid021F (j-8) (n-j-j) : ℤ) - ↑(0 : ℕ) ≠ 0
    omega
  rw [← Signed.value_horner, Nat.sub_add_cancel (by omega : 8 ≤ j),
    show n-j-j+8 = n-j+8-j by omega] at hp
  have hw : Jet.weight model021F.terms + Jet.weight (Pack.terms []) ≤ 2^16000 := by
    rw [show model021F.terms = Pack.terms grid021F from rfl]
    exact weight021F.trans (Nat.pow_le_pow_right (by decide) (by decide))
  exact Signed.witness (M:=model021F) (R:=Pack.terms []) (m:=m021F) (D:=960)
    (B:=16000) (b:=344) (by decide +kernel) degree021F degreeZero021F hw
    hp (by decide +kernel) checked021F hij hj hbad (Or.inr rfl)

end Erdos699.Seven
