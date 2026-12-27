module

public import Erdos699.EightApexPeak13_30_19
public import Erdos699.EightCarry17_36_26
public import Erdos699.EightCarry18_21_37
public import Erdos699.EightCarry19_21_32
public import Erdos699.EightCarry6_6_13
public import Erdos699.EightCuts237Third
public import Erdos699.EightEarlyFlip4201EstimatesPart0
public import Erdos699.EightEarlyFlip4201Negative
public import Erdos699.EightEarlyFlipTransfer
public import Erdos699.EightJointSlots

/-!
# Capped inequalities for position pattern 4201
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Flip4201.Part3
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

private def r39 : Erdos699.Seven.JointPade.Pair :=
  ⟨⟨4375,4374,1,38,42,64,1000,16576659,7246329,
   2785409178893665175779718700745227867994019151214108886848459072640622777210458735755028761183015463357122130413590013403744011044068844084491175176775531592299883120594958640,
   1605494428789057363397934935378728868618850352490041442365322176230106923079405895713588507709068476098658900068759677473318380099197668660287631003379008451620343614623162945878616098077328194985895909972278286434908159822549381668729310058044220613634651451767265206687973087416386284226191250309679001322825575685024332646527399878641010434835928291423336972793095147438292662978936550338213427833952442693717925106166743362291362311770366157276331821082851933053867309568131356671165962807906205848959474266142557056780353419165752790974192458370334260,
   576397800242522444052325282217565076322197901798084212520592000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   6664878032822846,79060,44473312,
   36124942459834667611319594002026205988252377448988002539688521511507845424240047604280068010225998009772692440805847785746202126794604368570526071905775760528021839254967113760270429150857934754218440038825981748334821566695999614330500053605182361952264764989843796657195218561639843688727297845503388639011189452226989525763226269273581423393877208875291320781326113063043292120901631972001545556130382194157250982341949257118516381240056958204507008607769081825972394410382568314228542277220100000647579384238349507228065227073711083177254709522,
   24230,1438082⟩,
   ⟨5,4,748973⟩, ⟨3,7,701721⟩⟩

private theorem numeric39 : r39.numeric 1000000 100000000 := by decide +kernel

private theorem common39 : r39.seed.common :=
  by
    intro k s hk hs
    exact (NewCarry.f19_21_32 ((show 78341 ≤ r39.seed.t by decide +kernel).trans hk) hs _ _ _).toSlot

def cut39 : Row := ⟨⟨0,1,1,0⟩, ⟨0,701721,748973,0⟩, 1438082⟩

theorem bound39 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut39.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 748973 + min (low 9 1000000 n 3) 701721 < 1438082 :=
    Twins.estimate hn.large hn.hn14 r39 numeric39 common39
  clear hn
  simp only [cut39, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private def r40 : Erdos699.Seven.JointPade.Pair :=
  ⟨⟨50,49,1,26,60,38,1000,236618,129370,
   549897436680165736919556039239860538258958099814336724439810716193432528,
   26594491038869594002672452920170807906055579098362511452705874069786351514132211257739203525015575460461084771570693633194033763684538366168433845075960426610987294891531905059715579191955145106388170792694482096433419144971004584445791653,
   48362638614382358662650543139349283152287345638039825025354000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   21629040036280,180598,9275,
   2867968546425903063256009048011155681993699834090818404465067385444743935309973045822102425876010781671159029649595687331536388140161725067385444743935309973045822102425876010781671159029649595687331536388140161725067385444743935309974,
   4715,1406604⟩,
   ⟨5,2,536751⟩, ⟨7,2,872047⟩⟩

private theorem numeric40 : r40.numeric 1000000 100000000 := by decide +kernel

private theorem common40 : r40.seed.common :=
  by
    intro k s hk hs
    exact (NewApexPeak.f13_30_19 ((show 175484 ≤ r40.seed.t by decide +kernel).trans hk) hs _ _ _).toSlot

def cut40 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,536751,872047⟩, 1406604⟩

theorem bound40 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut40.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 536751 + min (low 9 1000000 n 7) 872047 < 1406604 :=
    Twins.estimate hn.large hn.hn14 r40 numeric40 common40
  clear hn
  simp only [cut40, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private def r41 : Erdos699.Seven.JointPade.Pair :=
  ⟨⟨50,49,1,34,72,52,1000,230410,119615,
   2366256930501593044613799827858550632853095093591097792353328532474974459707612866184050667971,
   18012164500316841342838321319652758530523609561096624053167063280006955463564961680200414387408554890940323781544001493673210433254153581761778019570063335599267869287003771218799708638129584153310994832067805660475108604006756077448465669588831510669833266498794697611713015817361530492831798847220541882,
   7612150105946763904033962243776487873943409423077898065847760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   19970911114974,142748,1537632,
   11717501434212925642889068383887214307704368861462247526318325841293625522881937940937753636760941499656614846725354311044515202597240432040956483736030467628145095835674595742024099394393456951988512205781357307860398326777798588999188362364987201098832490478866204657551351688830617468939252044703,
   7448,1413453⟩,
   ⟨5,2,570096⟩, ⟨7,2,849580⟩⟩

private theorem numeric41 : r41.numeric 1000000 100000000 := by decide +kernel

private theorem common41 : r41.seed.common :=
  by
    intro k s hk hs
    exact (NewCarry.f17_36_26 ((show 140213 ≤ r41.seed.t by decide +kernel).trans hk) hs _ _ _).toSlot

def cut41 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,570096,849580⟩, 1413453⟩

theorem bound41 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut41.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 570096 + min (low 9 1000000 n 7) 849580 < 1413453 :=
    Twins.estimate hn.large hn.hn14 r41 numeric41 common41
  clear hn
  simp only [cut41, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private def r42 : Erdos699.Seven.JointPade.Pair :=
  ⟨⟨50,49,1,36,42,74,1000,208424,78558,
   12548724452590336173142103161810826721184662916977730501209441155312038067390558517408040011779174,
   545899907888292407963317400414463783721793575020673347351493503981512584394507559584885518099347190296294718260701370902327699184855540484822361122168903566474234300946190150341211198446153910540734975290064693660292752367178189959199081765824980112770884661720693648105626902944370988933120,
   43502418893256324469731169650037236615899518241356925677069800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   14782132350121,155459,2703473,
   201975663838380240243201756330179090060551619480007146141070763421717176387557782156507573776397988809209487204051973147133335528041152990986039069004942901223722226928103221300897031337098613524159479306802768143051548878054265753717532965929380467273022515852756805782783848775260563,
   6557,1468238⟩,
   ⟨5,2,794126⟩, ⟨7,2,680831⟩⟩

private theorem numeric42 : r42.numeric 1000000 100000000 := by decide +kernel

private theorem common42 : r42.seed.common :=
  by
    intro k s hk hs
    exact (NewCarry.f18_21_37 ((show 152570 ≤ r42.seed.t by decide +kernel).trans hk) hs _ _ _).toSlot

def cut42 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,794126,680831⟩, 1468238⟩

theorem bound42 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut42.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 794126 + min (low 9 1000000 n 7) 680831 < 1468238 :=
    Twins.estimate hn.large hn.hn14 r42 numeric42 common42
  clear hn
  simp only [cut42, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private def r43 : Erdos699.Seven.JointPade.Pair :=
  ⟨⟨50,49,1,36,36,78,1000,205488,73225,
   7036570936720317704651530260808830375027489217142309651114866594219974883285080739587624482612667,
   2022399645841447090595670451501779523549924884986467412877702369739306593390737701080672692588154541523884393368412723169972146029544426786859816581829980242873635991090354263693481147297089689638925752919563617289535391524118279152164582670226263757641458527407165376247184342962536547,
   287413717720913849148671561364532780659974130944396169665654000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   14166197836367,159732,45499690,
   44459353105620985150047369328968305682061419196146876762953330011698980806242855720555458729499036147279245199253005899600634641686569732672903925279490915212828922570681250795335089096211424737179528036344863008956764320811856080777693210657039641368985151327404648251449625262,
   6247,1473268⟩,
   ⟨5,2,845624⟩, ⟨7,2,645734⟩⟩

private theorem numeric43 : r43.numeric 1000000 100000000 := by decide +kernel

private theorem common43 : r43.seed.common :=
  by
    intro k s hk hs
    exact (NewCarry.f6_6_13 ((show 156723 ≤ r43.seed.t by decide +kernel).trans hk) hs _ _ _).toSlot

def cut43 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,845624,645734⟩, 1473268⟩

theorem bound43 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut43.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 845624 + min (low 9 1000000 n 7) 645734 < 1473268 :=
    Twins.estimate hn.large hn.hn14 r43 numeric43 common43
  clear hn
  simp only [cut43, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

def cut44 : Row := ⟨⟨1,1,0,1⟩, ⟨584497,870017,0,913192⟩, 2317782⟩

theorem bound44 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut44.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 584497 + min (low 9 1000000 n 3) 870017 + min (low 9 1000000 n 7) 913192 < 2317782 :=
    Erdos699.Peaks.Eight.Grid.StrongerThird.cut0 hn.large ((show 9 ≤ 14 by decide).trans hn.hn14)
  clear hn
  simp only [cut44, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut45 : Row := ⟨⟨1,1,1,0⟩, ⟨649738,443209,754322,0⟩, 1846497⟩

theorem bound45 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut45.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 443209 + min (low 9 1000000 n 5) 754322 + min (low 9 1000000 n 2) 649738 < 1846497 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=4) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=2) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=0) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact AP.Flip.rowNew4201_384_bound (i:=2) (j:=0) (l:=4)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut45, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut46 : Row := ⟨⟨1,1,1,0⟩, ⟨623943,510078,724376,0⟩, 1855461⟩

theorem bound46 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut46.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 510078 + min (low 9 1000000 n 5) 724376 + min (low 9 1000000 n 2) 623943 < 1855461 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=4) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=2) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=0) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact AP.Flip.rowNew4201_653_bound (i:=2) (j:=0) (l:=4)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut46, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut47 : Row := ⟨⟨1,1,1,0⟩, ⟨459459,856736,533415,0⟩, 1772719⟩

theorem bound47 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut47.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 856736 + min (low 9 1000000 n 5) 533415 + min (low 9 1000000 n 2) 459459 < 1772719 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=4) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=2) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=0) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact Estimates.bvarFull126_124_bound (s3:=2) (s5:=0) (s2:=4)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut47, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut48 : Row := ⟨⟨1,1,1,0⟩, ⟨432098,821832,501651,0⟩, 1696213⟩

theorem bound48 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut48.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 821832 + min (low 9 1000000 n 5) 501651 + min (low 9 1000000 n 2) 432098 < 1696213 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=4) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=2) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=0) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact Estimates.bvarFull126_184_bound (s3:=2) (s5:=0) (s2:=4)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut48, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut49 : Row := ⟨⟨1,1,1,0⟩, ⟨379613,935935,440717,0⟩, 1703477⟩

theorem bound49 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut49.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 935935 + min (low 9 1000000 n 5) 440717 + min (low 9 1000000 n 2) 379613 < 1703477 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=4) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=2) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=0) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact Estimates.bvarFull126_202_bound (s3:=2) (s5:=0) (s2:=4)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut49, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut50 : Row := ⟨⟨1,1,1,0⟩, ⟨497723,654187,577839,0⟩, 1720960⟩

theorem bound50 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut50.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 654187 + min (low 9 1000000 n 5) 577839 + min (low 9 1000000 n 2) 497723 < 1720960 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=4) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=2) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=0) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact Estimates.bvarMass125_214_bound (s3:=2) (s5:=0) (s2:=4)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut50, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut51 : Row := ⟨⟨1,1,1,0⟩, ⟨485300,659299,563416,0⟩, 1700730⟩

theorem bound51 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut51.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 659299 + min (low 9 1000000 n 5) 563416 + min (low 9 1000000 n 2) 485300 < 1700730 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=4) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=2) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=0) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact Estimates.bplus9_1_bound (s3:=2) (s5:=0) (s2:=4)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut51, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

end Erdos699.Peaks.Eight.Flip4201.Part3
