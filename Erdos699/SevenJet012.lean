module

public import Erdos699.SevenJet012Data
import Erdos699.SevenJetPack

/-!
# Interpolation for peak positions 0, 1, 2

The four pairs of coordinate lines contribute degree 174. A positive
degree-86 polynomial supplies all remaining orders. Each integer equality
below checks one grid point by packing all its low Taylor coefficients.
-/

@[expose] public section
namespace Erdos699.Seven
open Jet Peaks Peaks.Slots

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000

private def localCheck (M : Jet.Model) (s t : ℕ) :=
  Jet.valid M.terms s (t+8-s) (m012 (s+t) - M.fixed s t)

private theorem checks (M : Jet.Model) : Jet.Skew.check M m012 =
    ((localCheck M 0 0 && (localCheck M 0 1 && (localCheck M 0 2 && (localCheck M 0 3 && (localCheck M 0 4 && (localCheck M 0 5 && (localCheck M 0 6 && true))))))) &&
    ((localCheck M 1 0 && (localCheck M 1 1 && (localCheck M 1 2 && (localCheck M 1 3 && (localCheck M 1 4 && (localCheck M 1 5 && true)))))) &&
    ((localCheck M 2 0 && (localCheck M 2 1 && (localCheck M 2 2 && (localCheck M 2 3 && (localCheck M 2 4 && true))))) &&
    ((localCheck M 3 0 && (localCheck M 3 1 && (localCheck M 3 2 && (localCheck M 3 3 && true)))) &&
    ((localCheck M 4 0 && (localCheck M 4 1 && (localCheck M 4 2 && true))) &&
    ((localCheck M 5 0 && (localCheck M 5 1 && true)) &&
    ((localCheck M 6 0 && true) && true))))))) := by
  rfl

private theorem point00 : localCheck model012 0 0 = true := by
  apply Pack.valid_of_packed (s:=0) (t:=0) (r:=21) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point01 : localCheck model012 0 1 = true := by
  apply Pack.valid_of_packed (s:=0) (t:=1) (r:=14) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point02 : localCheck model012 0 2 = true := by
  apply Pack.valid_of_packed (s:=0) (t:=2) (r:=5) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point03 : localCheck model012 0 3 = true := by
  apply Pack.valid_of_packed (s:=0) (t:=3) (r:=22) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point04 : localCheck model012 0 4 = true := by
  apply Pack.valid_of_packed (s:=0) (t:=4) (r:=15) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point05 : localCheck model012 0 5 = true := by
  apply Pack.valid_of_packed (s:=0) (t:=5) (r:=6) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point06 : localCheck model012 0 6 = true := by rfl

private theorem point10 : localCheck model012 1 0 = true := by
  apply Pack.valid_of_packed (s:=1) (t:=0) (r:=14) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point11 : localCheck model012 1 1 = true := by
  apply Pack.valid_of_packed (s:=1) (t:=1) (r:=5) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point12 : localCheck model012 1 2 = true := by
  apply Pack.valid_of_packed (s:=1) (t:=2) (r:=21) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point13 : localCheck model012 1 3 = true := by
  apply Pack.valid_of_packed (s:=1) (t:=3) (r:=19) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point14 : localCheck model012 1 4 = true := by
  apply Pack.valid_of_packed (s:=1) (t:=4) (r:=16) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point15 : localCheck model012 1 5 = true := by
  apply Pack.valid_of_packed (s:=1) (t:=5) (r:=10) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point20 : localCheck model012 2 0 = true := by
  apply Pack.valid_of_packed (s:=2) (t:=0) (r:=5) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point21 : localCheck model012 2 1 = true := by
  apply Pack.valid_of_packed (s:=2) (t:=1) (r:=21) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point22 : localCheck model012 2 2 = true := by
  apply Pack.valid_of_packed (s:=2) (t:=2) (r:=18) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point23 : localCheck model012 2 3 = true := by
  apply Pack.valid_of_packed (s:=2) (t:=3) (r:=20) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point24 : localCheck model012 2 4 = true := by
  apply Pack.valid_of_packed (s:=2) (t:=4) (r:=20) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point30 : localCheck model012 3 0 = true := by
  apply Pack.valid_of_packed (s:=3) (t:=0) (r:=22) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point31 : localCheck model012 3 1 = true := by
  apply Pack.valid_of_packed (s:=3) (t:=1) (r:=19) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point32 : localCheck model012 3 2 = true := by
  apply Pack.valid_of_packed (s:=3) (t:=2) (r:=20) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point33 : localCheck model012 3 3 = true := by
  apply Pack.valid_of_packed (s:=3) (t:=3) (r:=25) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point40 : localCheck model012 4 0 = true := by
  apply Pack.valid_of_packed (s:=4) (t:=0) (r:=15) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point41 : localCheck model012 4 1 = true := by
  apply Pack.valid_of_packed (s:=4) (t:=1) (r:=16) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point42 : localCheck model012 4 2 = true := by
  apply Pack.valid_of_packed (s:=4) (t:=2) (r:=20) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point50 : localCheck model012 5 0 = true := by
  apply Pack.valid_of_packed (s:=5) (t:=0) (r:=6) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point51 : localCheck model012 5 1 = true := by
  apply Pack.valid_of_packed (s:=5) (t:=1) (r:=10) degree012 bound012 (by decide) (by decide)
  decide +kernel

private theorem point60 : localCheck model012 6 0 = true := by rfl

private theorem checked012 : Skew.check model012 m012 = true := by
  rw [checks,
    point00, point01, point02, point03, point04, point05, point06,
    point10, point11, point12, point13, point14, point15,
    point20, point21, point22, point23, point24,
    point30, point31, point32, point33,
    point40, point41, point42,
    point50, point51,
    point60]
  rfl

theorem poly012 {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 7 ≤ q ∧ q ∣ Nat.gcd (n.choose 7) (n.choose j)) :
    ∃ F : ℕ, 0 < F ∧ F ≤ 2^2112 * n^260 ∧
      ∀ p t : ℕ, p.Prime → 7 ≤ p → t < 7 → top n 7 p ∣ n-t →
        m012 t * depth n 7 p ≤ F.factorization p + (7^128 : ℕ).factorization p :=
  Jet.Skew.witness (M:=model012) (m:=m012) (D:=260) (B:=2112)
    (by decide +kernel) degree012 weight012 positive012
    (by decide +kernel) checked012 hij hj hbad (Or.inr rfl)

end Erdos699.Seven
