module

public import Erdos699.EightAPThin

/-!
# Estimates using the middle prime 3
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.OddThree
open Slots Nine AP
set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 200000
set_option maxRecDepth 16000

def bound5 : CostRow :=
  ⟨3,5,2,188,140,280,619486,675821,582120,
   6243497100631984462763194459586332611497196285329942301718313919250743477639531240240612206126983942319653862242813245790895951358576570612580352,
   56791506950414179020735601179807582553419493828897240665457349681147649785035183409508808418411210198589806757253670610343122130624735909847166660792276068067073416401008794186818456391299962597020207312604557210793760308046711851406213898763317589781130252917211403132770,
   207900,4535,1876825⟩

theorem bound5_valid : bound5.valid := by decide +kernel

theorem bound5_ready : bound5.ready :=
  readyThin (s:=⟨20,9,3,5,2,1,2⟩) (Y:=81) (W:=94) (A:=141) (D:=1) (m:=46) (k:=94) bound5_valid (by decide +kernel)

theorem bound5_bound {n s3 s5 s2 : ℕ} (hn : 2^100000000 ≤ n)
    (h3 : s3 < 8) (h5 : s5 < 8) (h2 : s2 < 8)
    (d3 : top n 8 3 ∣ n-s3) (d5 : top n 8 5 ∣ n-s5) (d2 : top n 8 2 ∣ n-s2)
    (hap : s5+s2 = 2*s3) (hne : s5 ≠ s2) :
    let L := low 8 1000000 n
    min (L 3) 619486 + min (L 5) 675821 + min (L 2) 582120 < 1876825 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s3) (j:=s5) (l:=s2) bound5_valid bound5_ready hn h3 h5 h2 d3 d5 d2 hap hne
    simp only [CostRow.value,bound5] at ht
    exact ht

def bound8 : CostRow :=
  ⟨3,5,2,200,140,280,660401,677229,583333,
   3121748550315992231381597229793166305748598142664971150859156959625371738819765620120306103063491971159826931121406622895447975679288285306290176,
   359813457633976870857188639395124872859271368555008634220107741970530351386088155910058284303641920233936628063986954151031207317960845877115021481361840175786537497268638306907211822605190243239728779199865395952870442581526742439167381914458254929432360461757946439680393216,
   208333,4586,1907046⟩

theorem bound8_valid : bound8.valid := by decide +kernel

theorem bound8_ready : bound8.ready :=
  readyThin (s:=⟨20,9,3,5,2,1,2⟩) (Y:=81) (W:=46) (A:=142) (D:=2) (m:=48) (k:=92) bound8_valid (by decide +kernel)

theorem bound8_bound {n s3 s5 s2 : ℕ} (hn : 2^100000000 ≤ n)
    (h3 : s3 < 8) (h5 : s5 < 8) (h2 : s2 < 8)
    (d3 : top n 8 3 ∣ n-s3) (d5 : top n 8 5 ∣ n-s5) (d2 : top n 8 2 ∣ n-s2)
    (hap : s5+s2 = 2*s3) (hne : s5 ≠ s2) :
    let L := low 8 1000000 n
    min (L 3) 660401 + min (L 5) 677229 + min (L 2) 583333 < 1907046 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s3) (j:=s5) (l:=s2) bound8_valid bound8_ready hn h3 h5 h2 d3 d5 d2 hap hne
    simp only [CostRow.value,bound8] at ht
    exact ht

def bound9 : CostRow :=
  ⟨3,5,2,132,90,180,664174,663408,571428,
   66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216768,
   372200558744139699652866777266011578140275435320605959656532160125561465141781456494891499510990219902985669616302227548336898568474466457290265205644618432669015909943649104164936,
   317460,2006,1893725⟩

theorem bound9_valid : bound9.valid := by decide +kernel

theorem bound9_ready : bound9.ready :=
  readyThin (s:=⟨20,9,3,5,2,1,2⟩) (Y:=81) (W:=30) (A:=92) (D:=2) (m:=31) (k:=59) bound9_valid (by decide +kernel)

theorem bound9_bound {n s3 s5 s2 : ℕ} (hn : 2^100000000 ≤ n)
    (h3 : s3 < 8) (h5 : s5 < 8) (h2 : s2 < 8)
    (d3 : top n 8 3 ∣ n-s3) (d5 : top n 8 5 ∣ n-s5) (d2 : top n 8 2 ∣ n-s2)
    (hap : s5+s2 = 2*s3) (hne : s5 ≠ s2) :
    let L := low 8 1000000 n
    min (L 3) 664174 + min (L 5) 663408 + min (L 2) 571428 < 1893725 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s3) (j:=s5) (l:=s2) bound9_valid bound9_ready hn h3 h5 h2 d3 d5 d2 hap hne
    simp only [CostRow.value,bound9] at ht
    exact ht

end Erdos699.Peaks.Eight.OddThree
