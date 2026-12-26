module

public import Erdos699.SevenJet120AData
import Erdos699.SevenJetSingle
import Erdos699.SevenJetChunks

/-!
# Interpolation for peak positions 1, 2, 0

The four pairs of coordinate lines contribute degree 200. A positive
degree-102 polynomial supplies all remaining orders. Each integer equality
below checks one grid point by packing all its low Taylor coefficients.
-/

@[expose] public section
namespace Erdos699.Seven
open Jet Peaks Peaks.Slots

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000

private def localCheck (M : Jet.Model) (s t : ℕ) :=
  Jet.valid M.terms s (t+8-s) (m120A (s+t) - M.fixed s t)

private theorem checks (M : Jet.Model) : Jet.Skew.check M m120A =
    ((localCheck M 0 0 && (localCheck M 0 1 && (localCheck M 0 2 && (localCheck M 0 3 && (localCheck M 0 4 && (localCheck M 0 5 && (localCheck M 0 6 && true))))))) &&
    ((localCheck M 1 0 && (localCheck M 1 1 && (localCheck M 1 2 && (localCheck M 1 3 && (localCheck M 1 4 && (localCheck M 1 5 && true)))))) &&
    ((localCheck M 2 0 && (localCheck M 2 1 && (localCheck M 2 2 && (localCheck M 2 3 && (localCheck M 2 4 && true))))) &&
    ((localCheck M 3 0 && (localCheck M 3 1 && (localCheck M 3 2 && (localCheck M 3 3 && true)))) &&
    ((localCheck M 4 0 && (localCheck M 4 1 && (localCheck M 4 2 && true))) &&
    ((localCheck M 5 0 && (localCheck M 5 1 && true)) &&
    ((localCheck M 6 0 && true) && true))))))) := by
  rfl

private noncomputable def pt00v78 : Nat := sevenBlock! grid120A 1791 32 0 0 78 25 0

private theorem pt00q78 : Jet.Dense.pack (grid120A.drop 78) 1791 32 0 0 0 = pt00v78 := by decide +kernel

private noncomputable def pt00v52 : Nat := sevenBlock! grid120A 1791 32 0 0 52 26 pt00v78

private theorem pt00p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 32 0 0 pt00v78 = pt00v52 := by
  decide +kernel

private theorem pt00q52 : Jet.Dense.pack (grid120A.drop 52) 1791 32 0 0 0 = pt00v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt00q78 pt00p52

private noncomputable def pt00v26 : Nat := sevenBlock! grid120A 1791 32 0 0 26 26 pt00v52

private theorem pt00p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 32 0 0 pt00v52 = pt00v26 := by
  decide +kernel

private theorem pt00q26 : Jet.Dense.pack (grid120A.drop 26) 1791 32 0 0 0 = pt00v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt00q52 pt00p26

private noncomputable def pt00v0 : Nat := sevenBlock! grid120A 1791 32 0 0 0 26 pt00v26

private theorem pt00p0 : Jet.Dense.pack (grid120A.take 26) 1791 32 0 0 pt00v26 = pt00v0 := by
  decide +kernel

private theorem pt00q0 : Jet.Dense.pack grid120A 1791 32 0 0 0 = pt00v0 :=
  Jet.Dense.first (count := 26) pt00q26 pt00p0

private theorem point00 : localCheck model120A 0 0 = true := by
  apply Dense.valid_single (s:=0) (t:=0) (r:=32) degree120A bound120A (by decide) (by decide)
  exact pt00q0.trans (by decide +kernel)

private noncomputable def pt01v78 : Nat := sevenBlock! grid120A 1791 9 0 1 78 25 0

private theorem pt01q78 : Jet.Dense.pack (grid120A.drop 78) 1791 9 0 1 0 = pt01v78 := by decide +kernel

private noncomputable def pt01v52 : Nat := sevenBlock! grid120A 1791 9 0 1 52 26 pt01v78

private theorem pt01p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 9 0 1 pt01v78 = pt01v52 := by
  decide +kernel

private theorem pt01q52 : Jet.Dense.pack (grid120A.drop 52) 1791 9 0 1 0 = pt01v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt01q78 pt01p52

private noncomputable def pt01v26 : Nat := sevenBlock! grid120A 1791 9 0 1 26 26 pt01v52

private theorem pt01p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 9 0 1 pt01v52 = pt01v26 := by
  decide +kernel

private theorem pt01q26 : Jet.Dense.pack (grid120A.drop 26) 1791 9 0 1 0 = pt01v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt01q52 pt01p26

private noncomputable def pt01v0 : Nat := sevenBlock! grid120A 1791 9 0 1 0 26 pt01v26

private theorem pt01p0 : Jet.Dense.pack (grid120A.take 26) 1791 9 0 1 pt01v26 = pt01v0 := by
  decide +kernel

private theorem pt01q0 : Jet.Dense.pack grid120A 1791 9 0 1 0 = pt01v0 :=
  Jet.Dense.first (count := 26) pt01q26 pt01p0

private theorem point01 : localCheck model120A 0 1 = true := by
  apply Dense.valid_single (s:=0) (t:=1) (r:=9) degree120A bound120A (by decide) (by decide)
  exact pt01q0.trans (by decide +kernel)

private noncomputable def pt02v78 : Nat := sevenBlock! grid120A 1791 9 0 2 78 25 0

private theorem pt02q78 : Jet.Dense.pack (grid120A.drop 78) 1791 9 0 2 0 = pt02v78 := by decide +kernel

private noncomputable def pt02v52 : Nat := sevenBlock! grid120A 1791 9 0 2 52 26 pt02v78

private theorem pt02p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 9 0 2 pt02v78 = pt02v52 := by
  decide +kernel

private theorem pt02q52 : Jet.Dense.pack (grid120A.drop 52) 1791 9 0 2 0 = pt02v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt02q78 pt02p52

private noncomputable def pt02v26 : Nat := sevenBlock! grid120A 1791 9 0 2 26 26 pt02v52

private theorem pt02p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 9 0 2 pt02v52 = pt02v26 := by
  decide +kernel

private theorem pt02q26 : Jet.Dense.pack (grid120A.drop 26) 1791 9 0 2 0 = pt02v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt02q52 pt02p26

private noncomputable def pt02v0 : Nat := sevenBlock! grid120A 1791 9 0 2 0 26 pt02v26

private theorem pt02p0 : Jet.Dense.pack (grid120A.take 26) 1791 9 0 2 pt02v26 = pt02v0 := by
  decide +kernel

private theorem pt02q0 : Jet.Dense.pack grid120A 1791 9 0 2 0 = pt02v0 :=
  Jet.Dense.first (count := 26) pt02q26 pt02p0

private theorem point02 : localCheck model120A 0 2 = true := by
  apply Dense.valid_single (s:=0) (t:=2) (r:=9) degree120A bound120A (by decide) (by decide)
  exact pt02q0.trans (by decide +kernel)

private noncomputable def pt03v78 : Nat := sevenBlock! grid120A 1791 25 0 3 78 25 0

private theorem pt03q78 : Jet.Dense.pack (grid120A.drop 78) 1791 25 0 3 0 = pt03v78 := by decide +kernel

private noncomputable def pt03v52 : Nat := sevenBlock! grid120A 1791 25 0 3 52 26 pt03v78

private theorem pt03p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 25 0 3 pt03v78 = pt03v52 := by
  decide +kernel

private theorem pt03q52 : Jet.Dense.pack (grid120A.drop 52) 1791 25 0 3 0 = pt03v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt03q78 pt03p52

private noncomputable def pt03v26 : Nat := sevenBlock! grid120A 1791 25 0 3 26 26 pt03v52

private theorem pt03p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 25 0 3 pt03v52 = pt03v26 := by
  decide +kernel

private theorem pt03q26 : Jet.Dense.pack (grid120A.drop 26) 1791 25 0 3 0 = pt03v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt03q52 pt03p26

private noncomputable def pt03v0 : Nat := sevenBlock! grid120A 1791 25 0 3 0 26 pt03v26

private theorem pt03p0 : Jet.Dense.pack (grid120A.take 26) 1791 25 0 3 pt03v26 = pt03v0 := by
  decide +kernel

private theorem pt03q0 : Jet.Dense.pack grid120A 1791 25 0 3 0 = pt03v0 :=
  Jet.Dense.first (count := 26) pt03q26 pt03p0

private theorem point03 : localCheck model120A 0 3 = true := by
  apply Dense.valid_single (s:=0) (t:=3) (r:=25) degree120A bound120A (by decide) (by decide)
  exact pt03q0.trans (by decide +kernel)

private noncomputable def pt04v78 : Nat := sevenBlock! grid120A 1791 17 0 4 78 25 0

private theorem pt04q78 : Jet.Dense.pack (grid120A.drop 78) 1791 17 0 4 0 = pt04v78 := by decide +kernel

private noncomputable def pt04v52 : Nat := sevenBlock! grid120A 1791 17 0 4 52 26 pt04v78

private theorem pt04p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 17 0 4 pt04v78 = pt04v52 := by
  decide +kernel

private theorem pt04q52 : Jet.Dense.pack (grid120A.drop 52) 1791 17 0 4 0 = pt04v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt04q78 pt04p52

private noncomputable def pt04v26 : Nat := sevenBlock! grid120A 1791 17 0 4 26 26 pt04v52

private theorem pt04p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 17 0 4 pt04v52 = pt04v26 := by
  decide +kernel

private theorem pt04q26 : Jet.Dense.pack (grid120A.drop 26) 1791 17 0 4 0 = pt04v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt04q52 pt04p26

private noncomputable def pt04v0 : Nat := sevenBlock! grid120A 1791 17 0 4 0 26 pt04v26

private theorem pt04p0 : Jet.Dense.pack (grid120A.take 26) 1791 17 0 4 pt04v26 = pt04v0 := by
  decide +kernel

private theorem pt04q0 : Jet.Dense.pack grid120A 1791 17 0 4 0 = pt04v0 :=
  Jet.Dense.first (count := 26) pt04q26 pt04p0

private theorem point04 : localCheck model120A 0 4 = true := by
  apply Dense.valid_single (s:=0) (t:=4) (r:=17) degree120A bound120A (by decide) (by decide)
  exact pt04q0.trans (by decide +kernel)

private noncomputable def pt05v78 : Nat := sevenBlock! grid120A 1791 7 0 5 78 25 0

private theorem pt05q78 : Jet.Dense.pack (grid120A.drop 78) 1791 7 0 5 0 = pt05v78 := by decide +kernel

private noncomputable def pt05v52 : Nat := sevenBlock! grid120A 1791 7 0 5 52 26 pt05v78

private theorem pt05p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 7 0 5 pt05v78 = pt05v52 := by
  decide +kernel

private theorem pt05q52 : Jet.Dense.pack (grid120A.drop 52) 1791 7 0 5 0 = pt05v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt05q78 pt05p52

private noncomputable def pt05v26 : Nat := sevenBlock! grid120A 1791 7 0 5 26 26 pt05v52

private theorem pt05p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 7 0 5 pt05v52 = pt05v26 := by
  decide +kernel

private theorem pt05q26 : Jet.Dense.pack (grid120A.drop 26) 1791 7 0 5 0 = pt05v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt05q52 pt05p26

private noncomputable def pt05v0 : Nat := sevenBlock! grid120A 1791 7 0 5 0 26 pt05v26

private theorem pt05p0 : Jet.Dense.pack (grid120A.take 26) 1791 7 0 5 pt05v26 = pt05v0 := by
  decide +kernel

private theorem pt05q0 : Jet.Dense.pack grid120A 1791 7 0 5 0 = pt05v0 :=
  Jet.Dense.first (count := 26) pt05q26 pt05p0

private theorem point05 : localCheck model120A 0 5 = true := by
  apply Dense.valid_single (s:=0) (t:=5) (r:=7) degree120A bound120A (by decide) (by decide)
  exact pt05q0.trans (by decide +kernel)

private theorem point06 : localCheck model120A 0 6 = true := by rfl

private noncomputable def pt10v78 : Nat := sevenBlock! grid120A 1791 9 1 0 78 25 0

private theorem pt10q78 : Jet.Dense.pack (grid120A.drop 78) 1791 9 1 0 0 = pt10v78 := by decide +kernel

private noncomputable def pt10v52 : Nat := sevenBlock! grid120A 1791 9 1 0 52 26 pt10v78

private theorem pt10p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 9 1 0 pt10v78 = pt10v52 := by
  decide +kernel

private theorem pt10q52 : Jet.Dense.pack (grid120A.drop 52) 1791 9 1 0 0 = pt10v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt10q78 pt10p52

private noncomputable def pt10v26 : Nat := sevenBlock! grid120A 1791 9 1 0 26 26 pt10v52

private theorem pt10p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 9 1 0 pt10v52 = pt10v26 := by
  decide +kernel

private theorem pt10q26 : Jet.Dense.pack (grid120A.drop 26) 1791 9 1 0 0 = pt10v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt10q52 pt10p26

private noncomputable def pt10v0 : Nat := sevenBlock! grid120A 1791 9 1 0 0 26 pt10v26

private theorem pt10p0 : Jet.Dense.pack (grid120A.take 26) 1791 9 1 0 pt10v26 = pt10v0 := by
  decide +kernel

private theorem pt10q0 : Jet.Dense.pack grid120A 1791 9 1 0 0 = pt10v0 :=
  Jet.Dense.first (count := 26) pt10q26 pt10p0

private theorem point10 : localCheck model120A 1 0 = true := by
  apply Dense.valid_single (s:=1) (t:=0) (r:=9) degree120A bound120A (by decide) (by decide)
  exact pt10q0.trans (by decide +kernel)

private noncomputable def pt11v78 : Nat := sevenBlock! grid120A 1791 12 1 1 78 25 0

private theorem pt11q78 : Jet.Dense.pack (grid120A.drop 78) 1791 12 1 1 0 = pt11v78 := by decide +kernel

private noncomputable def pt11v52 : Nat := sevenBlock! grid120A 1791 12 1 1 52 26 pt11v78

private theorem pt11p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 12 1 1 pt11v78 = pt11v52 := by
  decide +kernel

private theorem pt11q52 : Jet.Dense.pack (grid120A.drop 52) 1791 12 1 1 0 = pt11v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt11q78 pt11p52

private noncomputable def pt11v26 : Nat := sevenBlock! grid120A 1791 12 1 1 26 26 pt11v52

private theorem pt11p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 12 1 1 pt11v52 = pt11v26 := by
  decide +kernel

private theorem pt11q26 : Jet.Dense.pack (grid120A.drop 26) 1791 12 1 1 0 = pt11v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt11q52 pt11p26

private noncomputable def pt11v0 : Nat := sevenBlock! grid120A 1791 12 1 1 0 26 pt11v26

private theorem pt11p0 : Jet.Dense.pack (grid120A.take 26) 1791 12 1 1 pt11v26 = pt11v0 := by
  decide +kernel

private theorem pt11q0 : Jet.Dense.pack grid120A 1791 12 1 1 0 = pt11v0 :=
  Jet.Dense.first (count := 26) pt11q26 pt11p0

private theorem point11 : localCheck model120A 1 1 = true := by
  apply Dense.valid_single (s:=1) (t:=1) (r:=12) degree120A bound120A (by decide) (by decide)
  exact pt11q0.trans (by decide +kernel)

private noncomputable def pt12v78 : Nat := sevenBlock! grid120A 1791 25 1 2 78 25 0

private theorem pt12q78 : Jet.Dense.pack (grid120A.drop 78) 1791 25 1 2 0 = pt12v78 := by decide +kernel

private noncomputable def pt12v52 : Nat := sevenBlock! grid120A 1791 25 1 2 52 26 pt12v78

private theorem pt12p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 25 1 2 pt12v78 = pt12v52 := by
  decide +kernel

private theorem pt12q52 : Jet.Dense.pack (grid120A.drop 52) 1791 25 1 2 0 = pt12v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt12q78 pt12p52

private noncomputable def pt12v26 : Nat := sevenBlock! grid120A 1791 25 1 2 26 26 pt12v52

private theorem pt12p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 25 1 2 pt12v52 = pt12v26 := by
  decide +kernel

private theorem pt12q26 : Jet.Dense.pack (grid120A.drop 26) 1791 25 1 2 0 = pt12v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt12q52 pt12p26

private noncomputable def pt12v0 : Nat := sevenBlock! grid120A 1791 25 1 2 0 26 pt12v26

private theorem pt12p0 : Jet.Dense.pack (grid120A.take 26) 1791 25 1 2 pt12v26 = pt12v0 := by
  decide +kernel

private theorem pt12q0 : Jet.Dense.pack grid120A 1791 25 1 2 0 = pt12v0 :=
  Jet.Dense.first (count := 26) pt12q26 pt12p0

private theorem point12 : localCheck model120A 1 2 = true := by
  apply Dense.valid_single (s:=1) (t:=2) (r:=25) degree120A bound120A (by decide) (by decide)
  exact pt12q0.trans (by decide +kernel)

private noncomputable def pt13v78 : Nat := sevenBlock! grid120A 1791 23 1 3 78 25 0

private theorem pt13q78 : Jet.Dense.pack (grid120A.drop 78) 1791 23 1 3 0 = pt13v78 := by decide +kernel

private noncomputable def pt13v52 : Nat := sevenBlock! grid120A 1791 23 1 3 52 26 pt13v78

private theorem pt13p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 23 1 3 pt13v78 = pt13v52 := by
  decide +kernel

private theorem pt13q52 : Jet.Dense.pack (grid120A.drop 52) 1791 23 1 3 0 = pt13v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt13q78 pt13p52

private noncomputable def pt13v26 : Nat := sevenBlock! grid120A 1791 23 1 3 26 26 pt13v52

private theorem pt13p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 23 1 3 pt13v52 = pt13v26 := by
  decide +kernel

private theorem pt13q26 : Jet.Dense.pack (grid120A.drop 26) 1791 23 1 3 0 = pt13v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt13q52 pt13p26

private noncomputable def pt13v0 : Nat := sevenBlock! grid120A 1791 23 1 3 0 26 pt13v26

private theorem pt13p0 : Jet.Dense.pack (grid120A.take 26) 1791 23 1 3 pt13v26 = pt13v0 := by
  decide +kernel

private theorem pt13q0 : Jet.Dense.pack grid120A 1791 23 1 3 0 = pt13v0 :=
  Jet.Dense.first (count := 26) pt13q26 pt13p0

private theorem point13 : localCheck model120A 1 3 = true := by
  apply Dense.valid_single (s:=1) (t:=3) (r:=23) degree120A bound120A (by decide) (by decide)
  exact pt13q0.trans (by decide +kernel)

private noncomputable def pt14v78 : Nat := sevenBlock! grid120A 1791 20 1 4 78 25 0

private theorem pt14q78 : Jet.Dense.pack (grid120A.drop 78) 1791 20 1 4 0 = pt14v78 := by decide +kernel

private noncomputable def pt14v52 : Nat := sevenBlock! grid120A 1791 20 1 4 52 26 pt14v78

private theorem pt14p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 20 1 4 pt14v78 = pt14v52 := by
  decide +kernel

private theorem pt14q52 : Jet.Dense.pack (grid120A.drop 52) 1791 20 1 4 0 = pt14v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt14q78 pt14p52

private noncomputable def pt14v26 : Nat := sevenBlock! grid120A 1791 20 1 4 26 26 pt14v52

private theorem pt14p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 20 1 4 pt14v52 = pt14v26 := by
  decide +kernel

private theorem pt14q26 : Jet.Dense.pack (grid120A.drop 26) 1791 20 1 4 0 = pt14v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt14q52 pt14p26

private noncomputable def pt14v0 : Nat := sevenBlock! grid120A 1791 20 1 4 0 26 pt14v26

private theorem pt14p0 : Jet.Dense.pack (grid120A.take 26) 1791 20 1 4 pt14v26 = pt14v0 := by
  decide +kernel

private theorem pt14q0 : Jet.Dense.pack grid120A 1791 20 1 4 0 = pt14v0 :=
  Jet.Dense.first (count := 26) pt14q26 pt14p0

private theorem point14 : localCheck model120A 1 4 = true := by
  apply Dense.valid_single (s:=1) (t:=4) (r:=20) degree120A bound120A (by decide) (by decide)
  exact pt14q0.trans (by decide +kernel)

private noncomputable def pt15v78 : Nat := sevenBlock! grid120A 1791 13 1 5 78 25 0

private theorem pt15q78 : Jet.Dense.pack (grid120A.drop 78) 1791 13 1 5 0 = pt15v78 := by decide +kernel

private noncomputable def pt15v52 : Nat := sevenBlock! grid120A 1791 13 1 5 52 26 pt15v78

private theorem pt15p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 13 1 5 pt15v78 = pt15v52 := by
  decide +kernel

private theorem pt15q52 : Jet.Dense.pack (grid120A.drop 52) 1791 13 1 5 0 = pt15v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt15q78 pt15p52

private noncomputable def pt15v26 : Nat := sevenBlock! grid120A 1791 13 1 5 26 26 pt15v52

private theorem pt15p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 13 1 5 pt15v52 = pt15v26 := by
  decide +kernel

private theorem pt15q26 : Jet.Dense.pack (grid120A.drop 26) 1791 13 1 5 0 = pt15v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt15q52 pt15p26

private noncomputable def pt15v0 : Nat := sevenBlock! grid120A 1791 13 1 5 0 26 pt15v26

private theorem pt15p0 : Jet.Dense.pack (grid120A.take 26) 1791 13 1 5 pt15v26 = pt15v0 := by
  decide +kernel

private theorem pt15q0 : Jet.Dense.pack grid120A 1791 13 1 5 0 = pt15v0 :=
  Jet.Dense.first (count := 26) pt15q26 pt15p0

private theorem point15 : localCheck model120A 1 5 = true := by
  apply Dense.valid_single (s:=1) (t:=5) (r:=13) degree120A bound120A (by decide) (by decide)
  exact pt15q0.trans (by decide +kernel)

private noncomputable def pt20v78 : Nat := sevenBlock! grid120A 1791 9 2 0 78 25 0

private theorem pt20q78 : Jet.Dense.pack (grid120A.drop 78) 1791 9 2 0 0 = pt20v78 := by decide +kernel

private noncomputable def pt20v52 : Nat := sevenBlock! grid120A 1791 9 2 0 52 26 pt20v78

private theorem pt20p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 9 2 0 pt20v78 = pt20v52 := by
  decide +kernel

private theorem pt20q52 : Jet.Dense.pack (grid120A.drop 52) 1791 9 2 0 0 = pt20v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt20q78 pt20p52

private noncomputable def pt20v26 : Nat := sevenBlock! grid120A 1791 9 2 0 26 26 pt20v52

private theorem pt20p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 9 2 0 pt20v52 = pt20v26 := by
  decide +kernel

private theorem pt20q26 : Jet.Dense.pack (grid120A.drop 26) 1791 9 2 0 0 = pt20v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt20q52 pt20p26

private noncomputable def pt20v0 : Nat := sevenBlock! grid120A 1791 9 2 0 0 26 pt20v26

private theorem pt20p0 : Jet.Dense.pack (grid120A.take 26) 1791 9 2 0 pt20v26 = pt20v0 := by
  decide +kernel

private theorem pt20q0 : Jet.Dense.pack grid120A 1791 9 2 0 0 = pt20v0 :=
  Jet.Dense.first (count := 26) pt20q26 pt20p0

private theorem point20 : localCheck model120A 2 0 = true := by
  apply Dense.valid_single (s:=2) (t:=0) (r:=9) degree120A bound120A (by decide) (by decide)
  exact pt20q0.trans (by decide +kernel)

private noncomputable def pt21v78 : Nat := sevenBlock! grid120A 1791 25 2 1 78 25 0

private theorem pt21q78 : Jet.Dense.pack (grid120A.drop 78) 1791 25 2 1 0 = pt21v78 := by decide +kernel

private noncomputable def pt21v52 : Nat := sevenBlock! grid120A 1791 25 2 1 52 26 pt21v78

private theorem pt21p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 25 2 1 pt21v78 = pt21v52 := by
  decide +kernel

private theorem pt21q52 : Jet.Dense.pack (grid120A.drop 52) 1791 25 2 1 0 = pt21v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt21q78 pt21p52

private noncomputable def pt21v26 : Nat := sevenBlock! grid120A 1791 25 2 1 26 26 pt21v52

private theorem pt21p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 25 2 1 pt21v52 = pt21v26 := by
  decide +kernel

private theorem pt21q26 : Jet.Dense.pack (grid120A.drop 26) 1791 25 2 1 0 = pt21v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt21q52 pt21p26

private noncomputable def pt21v0 : Nat := sevenBlock! grid120A 1791 25 2 1 0 26 pt21v26

private theorem pt21p0 : Jet.Dense.pack (grid120A.take 26) 1791 25 2 1 pt21v26 = pt21v0 := by
  decide +kernel

private theorem pt21q0 : Jet.Dense.pack grid120A 1791 25 2 1 0 = pt21v0 :=
  Jet.Dense.first (count := 26) pt21q26 pt21p0

private theorem point21 : localCheck model120A 2 1 = true := by
  apply Dense.valid_single (s:=2) (t:=1) (r:=25) degree120A bound120A (by decide) (by decide)
  exact pt21q0.trans (by decide +kernel)

private noncomputable def pt22v78 : Nat := sevenBlock! grid120A 1791 20 2 2 78 25 0

private theorem pt22q78 : Jet.Dense.pack (grid120A.drop 78) 1791 20 2 2 0 = pt22v78 := by decide +kernel

private noncomputable def pt22v52 : Nat := sevenBlock! grid120A 1791 20 2 2 52 26 pt22v78

private theorem pt22p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 20 2 2 pt22v78 = pt22v52 := by
  decide +kernel

private theorem pt22q52 : Jet.Dense.pack (grid120A.drop 52) 1791 20 2 2 0 = pt22v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt22q78 pt22p52

private noncomputable def pt22v26 : Nat := sevenBlock! grid120A 1791 20 2 2 26 26 pt22v52

private theorem pt22p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 20 2 2 pt22v52 = pt22v26 := by
  decide +kernel

private theorem pt22q26 : Jet.Dense.pack (grid120A.drop 26) 1791 20 2 2 0 = pt22v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt22q52 pt22p26

private noncomputable def pt22v0 : Nat := sevenBlock! grid120A 1791 20 2 2 0 26 pt22v26

private theorem pt22p0 : Jet.Dense.pack (grid120A.take 26) 1791 20 2 2 pt22v26 = pt22v0 := by
  decide +kernel

private theorem pt22q0 : Jet.Dense.pack grid120A 1791 20 2 2 0 = pt22v0 :=
  Jet.Dense.first (count := 26) pt22q26 pt22p0

private theorem point22 : localCheck model120A 2 2 = true := by
  apply Dense.valid_single (s:=2) (t:=2) (r:=20) degree120A bound120A (by decide) (by decide)
  exact pt22q0.trans (by decide +kernel)

private noncomputable def pt23v78 : Nat := sevenBlock! grid120A 1791 23 2 3 78 25 0

private theorem pt23q78 : Jet.Dense.pack (grid120A.drop 78) 1791 23 2 3 0 = pt23v78 := by decide +kernel

private noncomputable def pt23v52 : Nat := sevenBlock! grid120A 1791 23 2 3 52 26 pt23v78

private theorem pt23p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 23 2 3 pt23v78 = pt23v52 := by
  decide +kernel

private theorem pt23q52 : Jet.Dense.pack (grid120A.drop 52) 1791 23 2 3 0 = pt23v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt23q78 pt23p52

private noncomputable def pt23v26 : Nat := sevenBlock! grid120A 1791 23 2 3 26 26 pt23v52

private theorem pt23p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 23 2 3 pt23v52 = pt23v26 := by
  decide +kernel

private theorem pt23q26 : Jet.Dense.pack (grid120A.drop 26) 1791 23 2 3 0 = pt23v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt23q52 pt23p26

private noncomputable def pt23v0 : Nat := sevenBlock! grid120A 1791 23 2 3 0 26 pt23v26

private theorem pt23p0 : Jet.Dense.pack (grid120A.take 26) 1791 23 2 3 pt23v26 = pt23v0 := by
  decide +kernel

private theorem pt23q0 : Jet.Dense.pack grid120A 1791 23 2 3 0 = pt23v0 :=
  Jet.Dense.first (count := 26) pt23q26 pt23p0

private theorem point23 : localCheck model120A 2 3 = true := by
  apply Dense.valid_single (s:=2) (t:=3) (r:=23) degree120A bound120A (by decide) (by decide)
  exact pt23q0.trans (by decide +kernel)

private noncomputable def pt24v78 : Nat := sevenBlock! grid120A 1791 23 2 4 78 25 0

private theorem pt24q78 : Jet.Dense.pack (grid120A.drop 78) 1791 23 2 4 0 = pt24v78 := by decide +kernel

private noncomputable def pt24v52 : Nat := sevenBlock! grid120A 1791 23 2 4 52 26 pt24v78

private theorem pt24p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 23 2 4 pt24v78 = pt24v52 := by
  decide +kernel

private theorem pt24q52 : Jet.Dense.pack (grid120A.drop 52) 1791 23 2 4 0 = pt24v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt24q78 pt24p52

private noncomputable def pt24v26 : Nat := sevenBlock! grid120A 1791 23 2 4 26 26 pt24v52

private theorem pt24p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 23 2 4 pt24v52 = pt24v26 := by
  decide +kernel

private theorem pt24q26 : Jet.Dense.pack (grid120A.drop 26) 1791 23 2 4 0 = pt24v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt24q52 pt24p26

private noncomputable def pt24v0 : Nat := sevenBlock! grid120A 1791 23 2 4 0 26 pt24v26

private theorem pt24p0 : Jet.Dense.pack (grid120A.take 26) 1791 23 2 4 pt24v26 = pt24v0 := by
  decide +kernel

private theorem pt24q0 : Jet.Dense.pack grid120A 1791 23 2 4 0 = pt24v0 :=
  Jet.Dense.first (count := 26) pt24q26 pt24p0

private theorem point24 : localCheck model120A 2 4 = true := by
  apply Dense.valid_single (s:=2) (t:=4) (r:=23) degree120A bound120A (by decide) (by decide)
  exact pt24q0.trans (by decide +kernel)

private noncomputable def pt30v78 : Nat := sevenBlock! grid120A 1791 25 3 0 78 25 0

private theorem pt30q78 : Jet.Dense.pack (grid120A.drop 78) 1791 25 3 0 0 = pt30v78 := by decide +kernel

private noncomputable def pt30v52 : Nat := sevenBlock! grid120A 1791 25 3 0 52 26 pt30v78

private theorem pt30p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 25 3 0 pt30v78 = pt30v52 := by
  decide +kernel

private theorem pt30q52 : Jet.Dense.pack (grid120A.drop 52) 1791 25 3 0 0 = pt30v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt30q78 pt30p52

private noncomputable def pt30v26 : Nat := sevenBlock! grid120A 1791 25 3 0 26 26 pt30v52

private theorem pt30p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 25 3 0 pt30v52 = pt30v26 := by
  decide +kernel

private theorem pt30q26 : Jet.Dense.pack (grid120A.drop 26) 1791 25 3 0 0 = pt30v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt30q52 pt30p26

private noncomputable def pt30v0 : Nat := sevenBlock! grid120A 1791 25 3 0 0 26 pt30v26

private theorem pt30p0 : Jet.Dense.pack (grid120A.take 26) 1791 25 3 0 pt30v26 = pt30v0 := by
  decide +kernel

private theorem pt30q0 : Jet.Dense.pack grid120A 1791 25 3 0 0 = pt30v0 :=
  Jet.Dense.first (count := 26) pt30q26 pt30p0

private theorem point30 : localCheck model120A 3 0 = true := by
  apply Dense.valid_single (s:=3) (t:=0) (r:=25) degree120A bound120A (by decide) (by decide)
  exact pt30q0.trans (by decide +kernel)

private noncomputable def pt31v78 : Nat := sevenBlock! grid120A 1791 23 3 1 78 25 0

private theorem pt31q78 : Jet.Dense.pack (grid120A.drop 78) 1791 23 3 1 0 = pt31v78 := by decide +kernel

private noncomputable def pt31v52 : Nat := sevenBlock! grid120A 1791 23 3 1 52 26 pt31v78

private theorem pt31p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 23 3 1 pt31v78 = pt31v52 := by
  decide +kernel

private theorem pt31q52 : Jet.Dense.pack (grid120A.drop 52) 1791 23 3 1 0 = pt31v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt31q78 pt31p52

private noncomputable def pt31v26 : Nat := sevenBlock! grid120A 1791 23 3 1 26 26 pt31v52

private theorem pt31p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 23 3 1 pt31v52 = pt31v26 := by
  decide +kernel

private theorem pt31q26 : Jet.Dense.pack (grid120A.drop 26) 1791 23 3 1 0 = pt31v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt31q52 pt31p26

private noncomputable def pt31v0 : Nat := sevenBlock! grid120A 1791 23 3 1 0 26 pt31v26

private theorem pt31p0 : Jet.Dense.pack (grid120A.take 26) 1791 23 3 1 pt31v26 = pt31v0 := by
  decide +kernel

private theorem pt31q0 : Jet.Dense.pack grid120A 1791 23 3 1 0 = pt31v0 :=
  Jet.Dense.first (count := 26) pt31q26 pt31p0

private theorem point31 : localCheck model120A 3 1 = true := by
  apply Dense.valid_single (s:=3) (t:=1) (r:=23) degree120A bound120A (by decide) (by decide)
  exact pt31q0.trans (by decide +kernel)

private noncomputable def pt32v78 : Nat := sevenBlock! grid120A 1791 23 3 2 78 25 0

private theorem pt32q78 : Jet.Dense.pack (grid120A.drop 78) 1791 23 3 2 0 = pt32v78 := by decide +kernel

private noncomputable def pt32v52 : Nat := sevenBlock! grid120A 1791 23 3 2 52 26 pt32v78

private theorem pt32p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 23 3 2 pt32v78 = pt32v52 := by
  decide +kernel

private theorem pt32q52 : Jet.Dense.pack (grid120A.drop 52) 1791 23 3 2 0 = pt32v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt32q78 pt32p52

private noncomputable def pt32v26 : Nat := sevenBlock! grid120A 1791 23 3 2 26 26 pt32v52

private theorem pt32p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 23 3 2 pt32v52 = pt32v26 := by
  decide +kernel

private theorem pt32q26 : Jet.Dense.pack (grid120A.drop 26) 1791 23 3 2 0 = pt32v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt32q52 pt32p26

private noncomputable def pt32v0 : Nat := sevenBlock! grid120A 1791 23 3 2 0 26 pt32v26

private theorem pt32p0 : Jet.Dense.pack (grid120A.take 26) 1791 23 3 2 pt32v26 = pt32v0 := by
  decide +kernel

private theorem pt32q0 : Jet.Dense.pack grid120A 1791 23 3 2 0 = pt32v0 :=
  Jet.Dense.first (count := 26) pt32q26 pt32p0

private theorem point32 : localCheck model120A 3 2 = true := by
  apply Dense.valid_single (s:=3) (t:=2) (r:=23) degree120A bound120A (by decide) (by decide)
  exact pt32q0.trans (by decide +kernel)

private noncomputable def pt33v78 : Nat := sevenBlock! grid120A 1791 29 3 3 78 25 0

private theorem pt33q78 : Jet.Dense.pack (grid120A.drop 78) 1791 29 3 3 0 = pt33v78 := by decide +kernel

private noncomputable def pt33v52 : Nat := sevenBlock! grid120A 1791 29 3 3 52 26 pt33v78

private theorem pt33p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 29 3 3 pt33v78 = pt33v52 := by
  decide +kernel

private theorem pt33q52 : Jet.Dense.pack (grid120A.drop 52) 1791 29 3 3 0 = pt33v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt33q78 pt33p52

private noncomputable def pt33v26 : Nat := sevenBlock! grid120A 1791 29 3 3 26 26 pt33v52

private theorem pt33p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 29 3 3 pt33v52 = pt33v26 := by
  decide +kernel

private theorem pt33q26 : Jet.Dense.pack (grid120A.drop 26) 1791 29 3 3 0 = pt33v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt33q52 pt33p26

private noncomputable def pt33v0 : Nat := sevenBlock! grid120A 1791 29 3 3 0 26 pt33v26

private theorem pt33p0 : Jet.Dense.pack (grid120A.take 26) 1791 29 3 3 pt33v26 = pt33v0 := by
  decide +kernel

private theorem pt33q0 : Jet.Dense.pack grid120A 1791 29 3 3 0 = pt33v0 :=
  Jet.Dense.first (count := 26) pt33q26 pt33p0

private theorem point33 : localCheck model120A 3 3 = true := by
  apply Dense.valid_single (s:=3) (t:=3) (r:=29) degree120A bound120A (by decide) (by decide)
  exact pt33q0.trans (by decide +kernel)

private noncomputable def pt40v78 : Nat := sevenBlock! grid120A 1791 17 4 0 78 25 0

private theorem pt40q78 : Jet.Dense.pack (grid120A.drop 78) 1791 17 4 0 0 = pt40v78 := by decide +kernel

private noncomputable def pt40v52 : Nat := sevenBlock! grid120A 1791 17 4 0 52 26 pt40v78

private theorem pt40p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 17 4 0 pt40v78 = pt40v52 := by
  decide +kernel

private theorem pt40q52 : Jet.Dense.pack (grid120A.drop 52) 1791 17 4 0 0 = pt40v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt40q78 pt40p52

private noncomputable def pt40v26 : Nat := sevenBlock! grid120A 1791 17 4 0 26 26 pt40v52

private theorem pt40p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 17 4 0 pt40v52 = pt40v26 := by
  decide +kernel

private theorem pt40q26 : Jet.Dense.pack (grid120A.drop 26) 1791 17 4 0 0 = pt40v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt40q52 pt40p26

private noncomputable def pt40v0 : Nat := sevenBlock! grid120A 1791 17 4 0 0 26 pt40v26

private theorem pt40p0 : Jet.Dense.pack (grid120A.take 26) 1791 17 4 0 pt40v26 = pt40v0 := by
  decide +kernel

private theorem pt40q0 : Jet.Dense.pack grid120A 1791 17 4 0 0 = pt40v0 :=
  Jet.Dense.first (count := 26) pt40q26 pt40p0

private theorem point40 : localCheck model120A 4 0 = true := by
  apply Dense.valid_single (s:=4) (t:=0) (r:=17) degree120A bound120A (by decide) (by decide)
  exact pt40q0.trans (by decide +kernel)

private noncomputable def pt41v78 : Nat := sevenBlock! grid120A 1791 20 4 1 78 25 0

private theorem pt41q78 : Jet.Dense.pack (grid120A.drop 78) 1791 20 4 1 0 = pt41v78 := by decide +kernel

private noncomputable def pt41v52 : Nat := sevenBlock! grid120A 1791 20 4 1 52 26 pt41v78

private theorem pt41p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 20 4 1 pt41v78 = pt41v52 := by
  decide +kernel

private theorem pt41q52 : Jet.Dense.pack (grid120A.drop 52) 1791 20 4 1 0 = pt41v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt41q78 pt41p52

private noncomputable def pt41v26 : Nat := sevenBlock! grid120A 1791 20 4 1 26 26 pt41v52

private theorem pt41p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 20 4 1 pt41v52 = pt41v26 := by
  decide +kernel

private theorem pt41q26 : Jet.Dense.pack (grid120A.drop 26) 1791 20 4 1 0 = pt41v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt41q52 pt41p26

private noncomputable def pt41v0 : Nat := sevenBlock! grid120A 1791 20 4 1 0 26 pt41v26

private theorem pt41p0 : Jet.Dense.pack (grid120A.take 26) 1791 20 4 1 pt41v26 = pt41v0 := by
  decide +kernel

private theorem pt41q0 : Jet.Dense.pack grid120A 1791 20 4 1 0 = pt41v0 :=
  Jet.Dense.first (count := 26) pt41q26 pt41p0

private theorem point41 : localCheck model120A 4 1 = true := by
  apply Dense.valid_single (s:=4) (t:=1) (r:=20) degree120A bound120A (by decide) (by decide)
  exact pt41q0.trans (by decide +kernel)

private noncomputable def pt42v78 : Nat := sevenBlock! grid120A 1791 23 4 2 78 25 0

private theorem pt42q78 : Jet.Dense.pack (grid120A.drop 78) 1791 23 4 2 0 = pt42v78 := by decide +kernel

private noncomputable def pt42v52 : Nat := sevenBlock! grid120A 1791 23 4 2 52 26 pt42v78

private theorem pt42p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 23 4 2 pt42v78 = pt42v52 := by
  decide +kernel

private theorem pt42q52 : Jet.Dense.pack (grid120A.drop 52) 1791 23 4 2 0 = pt42v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt42q78 pt42p52

private noncomputable def pt42v26 : Nat := sevenBlock! grid120A 1791 23 4 2 26 26 pt42v52

private theorem pt42p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 23 4 2 pt42v52 = pt42v26 := by
  decide +kernel

private theorem pt42q26 : Jet.Dense.pack (grid120A.drop 26) 1791 23 4 2 0 = pt42v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt42q52 pt42p26

private noncomputable def pt42v0 : Nat := sevenBlock! grid120A 1791 23 4 2 0 26 pt42v26

private theorem pt42p0 : Jet.Dense.pack (grid120A.take 26) 1791 23 4 2 pt42v26 = pt42v0 := by
  decide +kernel

private theorem pt42q0 : Jet.Dense.pack grid120A 1791 23 4 2 0 = pt42v0 :=
  Jet.Dense.first (count := 26) pt42q26 pt42p0

private theorem point42 : localCheck model120A 4 2 = true := by
  apply Dense.valid_single (s:=4) (t:=2) (r:=23) degree120A bound120A (by decide) (by decide)
  exact pt42q0.trans (by decide +kernel)

private noncomputable def pt50v78 : Nat := sevenBlock! grid120A 1791 7 5 0 78 25 0

private theorem pt50q78 : Jet.Dense.pack (grid120A.drop 78) 1791 7 5 0 0 = pt50v78 := by decide +kernel

private noncomputable def pt50v52 : Nat := sevenBlock! grid120A 1791 7 5 0 52 26 pt50v78

private theorem pt50p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 7 5 0 pt50v78 = pt50v52 := by
  decide +kernel

private theorem pt50q52 : Jet.Dense.pack (grid120A.drop 52) 1791 7 5 0 0 = pt50v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt50q78 pt50p52

private noncomputable def pt50v26 : Nat := sevenBlock! grid120A 1791 7 5 0 26 26 pt50v52

private theorem pt50p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 7 5 0 pt50v52 = pt50v26 := by
  decide +kernel

private theorem pt50q26 : Jet.Dense.pack (grid120A.drop 26) 1791 7 5 0 0 = pt50v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt50q52 pt50p26

private noncomputable def pt50v0 : Nat := sevenBlock! grid120A 1791 7 5 0 0 26 pt50v26

private theorem pt50p0 : Jet.Dense.pack (grid120A.take 26) 1791 7 5 0 pt50v26 = pt50v0 := by
  decide +kernel

private theorem pt50q0 : Jet.Dense.pack grid120A 1791 7 5 0 0 = pt50v0 :=
  Jet.Dense.first (count := 26) pt50q26 pt50p0

private theorem point50 : localCheck model120A 5 0 = true := by
  apply Dense.valid_single (s:=5) (t:=0) (r:=7) degree120A bound120A (by decide) (by decide)
  exact pt50q0.trans (by decide +kernel)

private noncomputable def pt51v78 : Nat := sevenBlock! grid120A 1791 13 5 1 78 25 0

private theorem pt51q78 : Jet.Dense.pack (grid120A.drop 78) 1791 13 5 1 0 = pt51v78 := by decide +kernel

private noncomputable def pt51v52 : Nat := sevenBlock! grid120A 1791 13 5 1 52 26 pt51v78

private theorem pt51p52 : Jet.Dense.pack ((grid120A.drop 52).take 26) 1791 13 5 1 pt51v78 = pt51v52 := by
  decide +kernel

private theorem pt51q52 : Jet.Dense.pack (grid120A.drop 52) 1791 13 5 1 0 = pt51v52 :=
  Jet.Dense.suffix (start := 52) (count := 26) pt51q78 pt51p52

private noncomputable def pt51v26 : Nat := sevenBlock! grid120A 1791 13 5 1 26 26 pt51v52

private theorem pt51p26 : Jet.Dense.pack ((grid120A.drop 26).take 26) 1791 13 5 1 pt51v52 = pt51v26 := by
  decide +kernel

private theorem pt51q26 : Jet.Dense.pack (grid120A.drop 26) 1791 13 5 1 0 = pt51v26 :=
  Jet.Dense.suffix (start := 26) (count := 26) pt51q52 pt51p26

private noncomputable def pt51v0 : Nat := sevenBlock! grid120A 1791 13 5 1 0 26 pt51v26

private theorem pt51p0 : Jet.Dense.pack (grid120A.take 26) 1791 13 5 1 pt51v26 = pt51v0 := by
  decide +kernel

private theorem pt51q0 : Jet.Dense.pack grid120A 1791 13 5 1 0 = pt51v0 :=
  Jet.Dense.first (count := 26) pt51q26 pt51p0

private theorem point51 : localCheck model120A 5 1 = true := by
  apply Dense.valid_single (s:=5) (t:=1) (r:=13) degree120A bound120A (by decide) (by decide)
  exact pt51q0.trans (by decide +kernel)

private theorem point60 : localCheck model120A 6 0 = true := by rfl

private theorem checked120A : Skew.check model120A m120A = true := by
  rw [checks,
    point00, point01, point02, point03, point04, point05, point06,
    point10, point11, point12, point13, point14, point15,
    point20, point21, point22, point23, point24,
    point30, point31, point32, point33,
    point40, point41, point42,
    point50, point51,
    point60]
  rfl

theorem poly120A {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 7 ≤ q ∧ q ∣ Nat.gcd (n.choose 7) (n.choose j)) :
    ∃ F : ℕ, 0 < F ∧ F ≤ 2^1466 * n^302 ∧
      ∀ p t : ℕ, p.Prime → 7 ≤ p → t < 7 → top n 7 p ∣ n-t →
        m120A t * depth n 7 p ≤ F.factorization p + (7^128 : ℕ).factorization p :=
  Jet.Skew.witness (M:=model120A) (m:=m120A) (D:=302) (B:=1466)
    (by decide +kernel) degree120A weight120A positive120A
    (by decide +kernel) checked120A hij hj hbad (Or.inr rfl)

end Erdos699.Seven
