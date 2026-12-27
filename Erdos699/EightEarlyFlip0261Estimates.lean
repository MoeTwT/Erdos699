module

public import Erdos699.EightEarlyAPOddShift
public import Erdos699.EightEarlyAPTrimBound
public import Erdos699.EightEvenMask12_19_3
public import Erdos699.EightEvenMask8_11_4
public import Erdos699.EightEarlyFlipReverseBound
public import Erdos699.EightEarlyFlipReverseMass17_36_2Bound
public import Erdos699.EightEarlyFlipReverseMass17_37_3Bound
public import Erdos699.EightEarlyFlipReverseMass19_38_2Bound

/-!
# Five estimates with 7 at the midpoint
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Flip0261.Estimates
open Slots Nine AP AP.Interval Erdos699.Seven.Analytic
set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 3000000

private theorem midBound12_19_3 : Trim.Bound 60 95 15 64036920184838 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,128073840369677,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (60*r) (95*r) (15*r))
    (S:=340) (r:=r) (L:=128073840369677) Sharp.sharp EvenCarry12_19_3.upper hr ?_
  intro q hq
  have h := EvenCarry12_19_3.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(60+95+15))] at h
  exact h

def input39 : CostRow :=
  ⟨7,3,2,150,155,310,804865,469553,592511,
   31474670922705612604923182008273351242077785915294967651826694315045913197951997984069227190663366920586774702481823123975530974879491475201230840841086435328,
   126069300317627267807100936844838418433466260057187556736040312840158776251031018773138267617479573523478912691766621570441296976136151946132854327043364302486867032855280646568669061135459140766722410892356919111790961794740642247839515143301336018023960329983324184321948304892522565914023497,
   191132,5304,1860991⟩

private theorem valid39 : input39.valid := by decide +kernel

theorem bound39 {n i j l : ℕ} (hn : 2^100000000 ≤ n)
    (hi : i < 8) (hj : j < 8) (hl : l < 8)
    (di : top n 8 7 ∣ n-i) (dj : top n 8 3 ∣ n-j) (dl : top n 8 2 ∣ n-l)
    (hap : j+l = 2*i) (hne : j ≠ l) :
    let L := low 8 1000000 n
    min (L 7) 804865 + min (L 3) 469553 + min (L 2) 592511 < 1860991 :=
  Trim.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input39) (Y:=49) (W:=6)
    (i:=i) (j:=j) (l:=l) midBound12_19_3 (by decide +kernel) valid39
    hn hi hj hl di dj dl hap hne

private theorem midBound8_11_4 : Trim.Bound 56 77 28 285229369720571680 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,570458739441143360,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (56*r) (77*r) (28*r))
    (S:=322) (r:=r) (L:=570458739441143360) Sharp.sharp EvenCarry8_11_4.upper hr ?_
  intro q hq
  have h := EvenCarry8_11_4.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(56+77+28))] at h
  exact h

def input40 : CostRow :=
  ⟨7,3,2,168,133,266,891578,398495,502845,
   1744414156369566746369574292124434435754164037296666406166240101003002521482096171041486405957409824491505066104648004869059980949379334260394233564305131831296,
   442393061553489071239032500829464576005665136017928249138842795573256718269543000076871101940071751553680287539082323301111492660113502689752714123836103374012384743920853963408213879663822626593095660110553729261228682542106637068749834597554113017657570485256762091435131144658466,
   189039,5161,1768680⟩

private theorem valid40 : input40.valid := by decide +kernel

theorem bound40 {n i j l : ℕ} (hn : 2^100000000 ≤ n)
    (hi : i < 8) (hj : j < 8) (hl : l < 8)
    (di : top n 8 7 ∣ n-i) (dj : top n 8 3 ∣ n-j) (dl : top n 8 2 ∣ n-l)
    (hap : j+l = 2*i) (hne : j ≠ l) :
    let L := low 8 1000000 n
    min (L 7) 891578 + min (L 3) 398495 + min (L 2) 502845 < 1768680 :=
  Trim.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input40) (Y:=49) (W:=3)
    (i:=i) (j:=j) (l:=l) midBound8_11_4 (by decide +kernel) valid40
    hn hi hj hl di dj dl hap hne

def input41 : CostRow :=
  ⟨7,3,2,90,159,318,629633,628006,792456,
   6288242361315635681943487154559695984637511307893127178579507814462822885140346908452236448516307253084813602717352067072,
   5422287269577343058224955569197011768188312195325520704211934741913307928204180667829137981173774431849692217037979960198048117912271708513818507013624862789751349545357380088823752838100100323849507516886457463993125858332031495693796031309925345,
   249200,3450,2042535⟩

private theorem valid41 : input41.valid := by decide +kernel

theorem bound41 {n i j l : ℕ} (hn : 2^100000000 ≤ n)
    (hi : i < 8) (hj : j < 8) (hl : l < 8)
    (di : top n 8 7 ∣ n-i) (dj : top n 8 3 ∣ n-j) (dl : top n 8 2 ∣ n-l)
    (hap : j+l = 2*i) (hne : j ≠ l) :
    let L := low 8 1000000 n
    min (L 7) 629633 + min (L 3) 628006 + min (L 2) 792456 < 2042535 :=
  Reverse.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input41) (Y:=49) (e:=102)
    (i:=i) (j:=j) (l:=l) Reverse.bound17_36_2 (by decide +kernel) valid41
    (by decide +kernel) rfl rfl rfl
    hn hi hj hl di dj dl hap hne

def input42 : CostRow :=
  ⟨7,3,2,84,162,324,604936,658669,831147,
   2229510174249454143990488563152358698853107662810805199184728271389998999617527380437909318801485516349526773472428032,
   3518838911335024207897212200716074424336528975716816993420029970815856539514433008230635715164094394862836055122129863092460622738482425976783755778351928884470926272138460296832127193026313063143352370659878451275787294376639082709967709274927,
   256527,3310,2075425⟩

private theorem valid42 : input42.valid := by decide +kernel

theorem bound42 {n i j l : ℕ} (hn : 2^100000000 ≤ n)
    (hi : i < 8) (hj : j < 8) (hl : l < 8)
    (di : top n 8 7 ∣ n-i) (dj : top n 8 3 ∣ n-j) (dl : top n 8 2 ∣ n-l)
    (hap : j+l = 2*i) (hne : j ≠ l) :
    let L := low 8 1000000 n
    min (L 7) 604936 + min (L 3) 658669 + min (L 2) 831147 < 2075425 :=
  Reverse.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input42) (Y:=49) (e:=102)
    (i:=i) (j:=j) (l:=l) Reverse.bound17_37_3 (by decide +kernel) valid42
    (by decide +kernel) rfl rfl rfl
    hn hi hj hl di dj dl hap hne

def input43 : CostRow :=
  ⟨7,3,2,102,171,342,678990,642660,810947,
   8976773441781001869190958401247580538620830782424086482955626581648382576840714051369823998187535641728105399661946515614597120,
   17634096900130819678351564685342289712130019609919855337602867535787931488852916861253100789846887940859783804974687682527585424534044549773490303275639743436458205136274707174127456182387423404581057961446882171900753190664881238374075841235013363646392966009646590,
   237119,3885,2089335⟩

private theorem valid43 : input43.valid := by decide +kernel

theorem bound43 {n i j l : ℕ} (hn : 2^100000000 ≤ n)
    (hi : i < 8) (hj : j < 8) (hl : l < 8)
    (di : top n 8 7 ∣ n-i) (dj : top n 8 3 ∣ n-j) (dl : top n 8 2 ∣ n-l)
    (hap : j+l = 2*i) (hne : j ≠ l) :
    let L := low 8 1000000 n
    min (L 7) 678990 + min (L 3) 642660 + min (L 2) 810947 < 2089335 :=
  Reverse.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input43) (Y:=49) (e:=108)
    (i:=i) (j:=j) (l:=l) Reverse.bound19_38_2 (by decide +kernel) valid43
    (by decide +kernel) rfl rfl rfl
    hn hi hj hl di dj dl hap hne

end Erdos699.Peaks.Eight.Flip0261.Estimates
