module

public import Erdos699.EightCommonProfiles
public import Erdos699.EightEarlyFlip0125Part0
public import Erdos699.EightEarlyFlip0125Part1
public import Erdos699.EightEarlyFlip0125Part2
public import Erdos699.EightEarlyFlip1026Part0
public import Erdos699.EightEarlyFlip1026Part1
public import Erdos699.EightEarlyFlip1206Part2
public import Erdos699.EightEarlyFlip2160Part1
public import Erdos699.EightEarlyFlip2160Part2
public import Erdos699.EightEarlyFlip2170Part0
public import Erdos699.EightEarlyFlip2170Part1
public import Erdos699.EightEarlyFlip4201Part0
public import Erdos699.EightEarlyFlip4201Part1
public import Erdos699.EightEarlyGridBounds
public import Erdos699.EightEarlyRoad2120Part2
public import Erdos699.EightJoint0134Part0
public import Erdos699.EightJoint0134Part1
public import Erdos699.EightJoint7120Part0
public import Erdos699.EightJoint7120Part1
public import Erdos699.EightPair37First
public import Erdos699.EightProduct0102Part0
public import Erdos699.EightProduct02111200Part1
public import Erdos699.EightProduct2021Part0
public import Erdos699.EightReverseSevenMid
public import Erdos699.EightStrongerCross
public import Erdos699.EightStrongerEast
public import Erdos699.EightStrongerExtra
public import Erdos699.EightStrongerPairs
public import Erdos699.EightStrongerWest
import all Erdos699.EightEarlyFlip0125Part0
import all Erdos699.EightEarlyFlip0125Part1
import all Erdos699.EightEarlyFlip0125Part2
import all Erdos699.EightEarlyFlip1026Part0
import all Erdos699.EightEarlyFlip1026Part1
import all Erdos699.EightEarlyFlip1206Part2
import all Erdos699.EightEarlyFlip2160Part1
import all Erdos699.EightEarlyFlip2160Part2
import all Erdos699.EightEarlyFlip2170Part0
import all Erdos699.EightEarlyFlip2170Part1
import all Erdos699.EightEarlyFlip4201Part0
import all Erdos699.EightEarlyFlip4201Part1
import all Erdos699.EightEarlyRoad2120Part2
import all Erdos699.EightJoint0134Part0
import all Erdos699.EightJoint0134Part1
import all Erdos699.EightJoint7120Part0
import all Erdos699.EightJoint7120Part1
import all Erdos699.EightProduct0102Part0
import all Erdos699.EightProduct02111200Part1
import all Erdos699.EightProduct2021Part0

/-!
# Existing pair and triple estimates for the order 2071
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Seven2071.Rows
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def col0 : Row := ⟨⟨1,1,0,1⟩, ⟨541586,429196,0,836233⟩, 1798745⟩

theorem valid0 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col0.holds (levels n) := by
  have hu : 2 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[2]) (List.getElem_mem hu)

def col1 : Row := ⟨⟨1,1,0,1⟩, ⟨494545,391918,0,857519⟩, 1740361⟩

theorem valid1 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col1.holds (levels n) := by
  have hu : 3 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[3]) (List.getElem_mem hu)

def col2 : Row := ⟨⟨1,1,0,1⟩, ⟨486842,385813,0,997349⟩, 1805795⟩

theorem valid2 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col2.holds (levels n) := by
  have hu : 5 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[5]) (List.getElem_mem hu)

def col3 : Row := ⟨⟨1,1,0,0⟩, ⟨673417,711560,0,0⟩, 1384263⟩

theorem valid3 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col3.holds (levels n) := by
  have hu : 7 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[7]) (List.getElem_mem hu)

def col4 : Row := ⟨⟨0,1,1,0⟩, ⟨0,749392,627337,0⟩, 1376104⟩

theorem valid4 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col4.holds (levels n) := by
  have hu : 15 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[15]) (List.getElem_mem hu)

def col5 : Row := ⟨⟨0,1,1,0⟩, ⟨0,678375,757182,0⟩, 1431177⟩

theorem valid5 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col5.holds (levels n) := by
  have hu : 16 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[16]) (List.getElem_mem hu)

def col6 : Row := ⟨⟨0,1,1,0⟩, ⟨0,921335,423445,0⟩, 1339097⟩

theorem valid6 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col6.holds (levels n) := by
  have hu : 17 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[17]) (List.getElem_mem hu)

def col7 : Row := ⟨⟨0,1,0,1⟩, ⟨0,890731,0,835254⟩, 1725466⟩

theorem valid7 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col7.holds (levels n) := by
  have hu : 20 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[20]) (List.getElem_mem hu)

def col8 : Row := ⟨⟨1,1,0,0⟩, ⟨667753,874914,0,0⟩, 1523197⟩

theorem valid8 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col8.holds (levels n) := by
  have hu : 21 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[21]) (List.getElem_mem hu)

def col9 : Row := ⟨⟨1,1,0,0⟩, ⟨707326,747391,0,0⟩, 1417473⟩

theorem valid9 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col9.holds (levels n) := by
  have hu : 22 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[22]) (List.getElem_mem hu)

def col10 : Row := ⟨⟨1,1,0,0⟩, ⟨842031,684403,0,0⟩, 1518167⟩

theorem valid10 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col10.holds (levels n) := by
  have hu : 23 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[23]) (List.getElem_mem hu)

def col11 : Row := ⟨⟨1,1,0,0⟩, ⟨886858,593491,0,0⟩, 1478945⟩

theorem valid11 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col11.holds (levels n) := by
  have hu : 24 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[24]) (List.getElem_mem hu)

def col12 : Row := ⟨⟨1,1,0,0⟩, ⟨633805,870616,0,0⟩, 1504172⟩

theorem valid12 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col12.holds (levels n) := by
  have hu : 27 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[27]) (List.getElem_mem hu)

def col13 : Row := ⟨⟨1,0,0,1⟩, ⟨750184,0,0,702011⟩, 1427730⟩

theorem valid13 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col13.holds (levels n) := by
  have hu : 29 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[29]) (List.getElem_mem hu)

def col14 : Row := ⟨⟨0,1,1,0⟩, ⟨0,812005,609433,0⟩, 1409159⟩

theorem valid14 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col14.holds (levels n) := by
  have hu : 30 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[30]) (List.getElem_mem hu)

def col15 : Row := ⟨⟨0,1,1,0⟩, ⟨0,820744,560871,0⟩, 1380989⟩

theorem valid15 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col15.holds (levels n) := by
  have hu : 31 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[31]) (List.getElem_mem hu)

def col16 : Row := ⟨⟨0,1,1,0⟩, ⟨0,828470,539416,0⟩, 1366850⟩

theorem valid16 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col16.holds (levels n) := by
  have hu : 32 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[32]) (List.getElem_mem hu)

def col17 : Row := ⟨⟨0,1,1,0⟩, ⟨0,867327,509789,0⟩, 1373608⟩

theorem valid17 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col17.holds (levels n) := by
  have hu : 33 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[33]) (List.getElem_mem hu)

def col18 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,632300,764490⟩, 1381665⟩

theorem valid18 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col18.holds (levels n) := by
  have hu : 34 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[34]) (List.getElem_mem hu)

def col19 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,394807,979816⟩, 1351911⟩

theorem valid19 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col19.holds (levels n) := by
  have hu : 35 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[35]) (List.getElem_mem hu)

def col20 : Row := ⟨⟨0,1,1,0⟩, ⟨0,578714,937660,0⟩, 1493621⟩

theorem valid20 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col20.holds (levels n) := by
  have hu : 39 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[39]) (List.getElem_mem hu)

def col21 : Row := ⟨⟨0,1,1,0⟩, ⟨0,812620,578734,0⟩, 1388742⟩

theorem valid21 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col21.holds (levels n) := by
  have hu : 40 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[40]) (List.getElem_mem hu)

def col22 : Row := ⟨⟨1,1,0,1⟩, ⟨537427,836146,0,754374⟩, 2127947⟩

theorem valid22 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col22.holds (levels n) := by
  have hu : 45 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[45]) (List.getElem_mem hu)

def col23 : Row := ⟨⟨1,1,0,1⟩, ⟨592511,469553,0,804865⟩, 1860991⟩

theorem valid23 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col23.holds (levels n) := by
  have hu : 46 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[46]) (List.getElem_mem hu)

def col24 : Row := ⟨⟨1,1,0,1⟩, ⟨502845,398495,0,891578⟩, 1768680⟩

theorem valid24 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col24.holds (levels n) := by
  have hu : 47 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[47]) (List.getElem_mem hu)

def col25 : Row := ⟨⟨1,1,0,1⟩, ⟨810947,642660,0,678990⟩, 2089335⟩

theorem valid25 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col25.holds (levels n) := by
  have hu : 50 < ReverseSeven.rows.length := by decide +kernel
  exact ReverseSeven.valid_all hn (ReverseSeven.rows[50]) (List.getElem_mem hu)

def col26 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,312255,977151⟩, 1287043⟩

open Flip2160.Part2 in
theorem valid26 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col26.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 312255 + min (low 9 1000000 n 7) 977151 < 1287043 :=
    Twins.estimate hn.large hn.hn14 r25 numeric25 common25
  clear * - h
  simp only [col26, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col27 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,556116,871602⟩, 1416278⟩

open Flip2170.Part1 in
theorem valid27 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col27.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 556116 + min (low 9 1000000 n 7) 871602 < 1416278 :=
    Twins.estimate hn.large hn.hn14 r14 numeric14 common14
  clear * - h
  simp only [col27, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col28 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,593338,827749⟩, 1409777⟩

open Flip1026.Part1 in
theorem valid28 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col28.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 593338 + min (low 9 1000000 n 7) 827749 < 1409777 :=
    Twins.estimate hn.large hn.hn14 r15 numeric15 common15
  clear * - h
  simp only [col28, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col29 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,626040,756921⟩, 1377885⟩

open Flip2160.Part2 in
theorem valid29 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col29.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 626040 + min (low 9 1000000 n 7) 756921 < 1377885 :=
    Twins.estimate hn.large hn.hn14 r22 numeric22 common22
  clear * - h
  simp only [col29, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col30 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,770066,698293⟩, 1458014⟩

open Flip2160.Part2 in
theorem valid30 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col30.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 770066 + min (low 9 1000000 n 7) 698293 < 1458014 :=
    Twins.estimate hn.large hn.hn14 r23 numeric23 common23
  clear * - h
  simp only [col30, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col31 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,794126,680831⟩, 1468238⟩

open Flip0125.Part2 in
theorem valid31 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col31.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 794126 + min (low 9 1000000 n 7) 680831 < 1468238 :=
    Twins.estimate hn.large hn.hn14 r25 numeric25 common25
  clear * - h
  simp only [col31, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col32 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,845624,645734⟩, 1473268⟩

open Flip0125.Part2 in
theorem valid32 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col32.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 845624 + min (low 9 1000000 n 7) 645734 < 1473268 :=
    Twins.estimate hn.large hn.hn14 r26 numeric26 common26
  clear * - h
  simp only [col32, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col33 : Row := ⟨⟨0,1,1,0⟩, ⟨0,647666,779383,0⟩, 1425950⟩

open Flip4201.Part1 in
theorem valid33 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col33.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 779383 + min (low 9 1000000 n 3) 647666 < 1425950 :=
    Twins.estimate hn.large hn.hn14 r15 numeric15 common15
  clear * - h
  simp only [col33, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col34 : Row := ⟨⟨0,1,1,0⟩, ⟨0,701721,748973,0⟩, 1438082⟩

open Flip1026.Part1 in
theorem valid34 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col34.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 748973 + min (low 9 1000000 n 3) 701721 < 1438082 :=
    Twins.estimate hn.large hn.hn14 r18 numeric18 common18
  clear * - h
  simp only [col34, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col35 : Row := ⟨⟨0,1,1,0⟩, ⟨0,772648,625940,0⟩, 1391733⟩

open Joint7120.Part1 in
theorem valid35 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col35.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 625940 + min (low 9 1000000 n 3) 772648 < 1391733 :=
    Twins.estimate hn.large hn.hn14 r19 numeric19 common19
  clear * - h
  simp only [col35, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col36 : Row := ⟨⟨0,1,1,0⟩, ⟨0,801914,585606,0⟩, 1386747⟩

open Flip1026.Part1 in
theorem valid36 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col36.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 585606 + min (low 9 1000000 n 3) 801914 < 1386747 :=
    Twins.estimate hn.large hn.hn14 r12 numeric12 common12
  clear * - h
  simp only [col36, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col37 : Row := ⟨⟨0,1,1,0⟩, ⟨0,851542,534637,0⟩, 1377506⟩

open Flip4201.Part0 in
theorem valid37 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col37.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 534637 + min (low 9 1000000 n 3) 851542 < 1377506 :=
    Twins.estimate hn.large hn.hn14 r2 numeric2 common2
  clear * - h
  simp only [col37, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col38 : Row := ⟨⟨0,1,1,0⟩, ⟨0,852653,520866,0⟩, 1371992⟩

open Flip2160.Part1 in
theorem valid38 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col38.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 520866 + min (low 9 1000000 n 3) 852653 < 1371992 :=
    Twins.estimate hn.large hn.hn14 r16 numeric16 common16
  clear * - h
  simp only [col38, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col39 : Row := ⟨⟨0,1,1,0⟩, ⟨0,870789,517328,0⟩, 1382238⟩

open Flip1026.Part0 in
theorem valid39 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col39.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 517328 + min (low 9 1000000 n 3) 870789 < 1382238 :=
    Twins.estimate hn.large hn.hn14 r1 numeric1 common1
  clear * - h
  simp only [col39, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col40 : Row := ⟨⟨0,1,0,1⟩, ⟨0,874678,0,901392⟩, 1775560⟩

open Road2120.Part2 in
theorem valid40 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col40.holds (levels n) := by
  have h : min (low 9 1000000 n 7) 901392 + min (low 9 1000000 n 3) 874678 < 1775560 :=
    Twins.estimate hn.large hn.hn14 r27 numeric27 common27
  clear * - h
  simp only [col40, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col41 : Row := ⟨⟨0,1,1,0⟩, ⟨0,890419,460789,0⟩, 1349908⟩

open Flip1026.Part1 in
theorem valid41 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col41.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 460789 + min (low 9 1000000 n 3) 890419 < 1349908 :=
    Twins.estimate hn.large hn.hn14 r14 numeric14 common14
  clear * - h
  simp only [col41, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col42 : Row := ⟨⟨0,1,0,1⟩, ⟨0,890549,0,835083⟩, 1725316⟩

open Flip0125.Part1 in
theorem valid42 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col42.holds (levels n) := by
  have h : min (low 9 1000000 n 7) 835083 + min (low 9 1000000 n 3) 890549 < 1725316 :=
    Twins.estimate hn.large hn.hn14 r10 numeric10 common10
  clear * - h
  simp only [col42, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col43 : Row := ⟨⟨0,1,1,0⟩, ⟨0,901961,443185,0⟩, 1344070⟩

open Flip0125.Part0 in
theorem valid43 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col43.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 443185 + min (low 9 1000000 n 3) 901961 < 1344070 :=
    Twins.estimate hn.large hn.hn14 r8 numeric8 common8
  clear * - h
  simp only [col43, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col44 : Row := ⟨⟨0,1,0,1⟩, ⟨0,924835,0,837255⟩, 1747966⟩

theorem valid44 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col44.holds (levels n) :=
  Pair37.cut9914_holds hn.large hn.hn14

def col45 : Row := ⟨⟨0,1,1,0⟩, ⟨0,924860,402597,0⟩, 1323227⟩

open Flip2170.Part0 in
theorem valid45 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col45.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 402597 + min (low 9 1000000 n 3) 924860 < 1323227 :=
    Twins.estimate hn.large hn.hn14 r10 numeric10 common10
  clear * - h
  simp only [col45, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col46 : Row := ⟨⟨0,1,1,0⟩, ⟨0,929699,427289,0⟩, 1346448⟩

open Joint7120.Part1 in
theorem valid46 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col46.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 427289 + min (low 9 1000000 n 3) 929699 < 1346448 :=
    Twins.estimate hn.large hn.hn14 r24 numeric24 common24
  clear * - h
  simp only [col46, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col47 : Row := ⟨⟨0,1,0,1⟩, ⟨0,1000000,0,711571⟩, 1683970⟩

theorem valid47 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col47.holds (levels n) :=
  Pair37.cut3_holds hn.large hn.hn14

def col48 : Row := ⟨⟨1,1,0,0⟩, ⟨566771,935741,0,0⟩, 1499637⟩

open Product02111200.Part1 in
theorem valid48 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col48.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 935741 + min (low 9 1000000 n 2) 566771 < 1499637 :=
    Twins.estimate hn.large hn.hn14 r18 numeric18 common18
  clear * - h
  simp only [col48, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col49 : Row := ⟨⟨1,1,0,0⟩, ⟨576780,1000000,0,0⟩, 1551273⟩

open Joint0134.Part1 in
theorem valid49 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col49.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 1000000 + min (low 9 1000000 n 2) 576780 < 1551273 :=
    Twins.estimate hn.large hn.hn14 r26 numeric26 common26
  clear * - h
  simp only [col49, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col50 : Row := ⟨⟨1,1,0,0⟩, ⟨630276,887967,0,0⟩, 1517176⟩

open Product0102.Part0 in
theorem valid50 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col50.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 887967 + min (low 9 1000000 n 2) 630276 < 1517176 :=
    Twins.estimate hn.large hn.hn14 r16 numeric16 common16
  clear * - h
  simp only [col50, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col51 : Row := ⟨⟨1,1,0,0⟩, ⟨647374,866454,0,0⟩, 1511652⟩

open Product2021.Part0 in
theorem valid51 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col51.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 866454 + min (low 9 1000000 n 2) 647374 < 1511652 :=
    Twins.estimate hn.large hn.hn14 r6 numeric6 common6
  clear * - h
  simp only [col51, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col52 : Row := ⟨⟨1,1,0,0⟩, ⟨679365,828283,0,0⟩, 1497244⟩

open Joint0134.Part0 in
theorem valid52 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col52.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 828283 + min (low 9 1000000 n 2) 679365 < 1497244 :=
    Twins.estimate hn.large hn.hn14 r4 numeric4 common4
  clear * - h
  simp only [col52, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col53 : Row := ⟨⟨1,1,0,0⟩, ⟨687060,837665,0,0⟩, 1502876⟩

open Joint7120.Part0 in
theorem valid53 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col53.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 837665 + min (low 9 1000000 n 2) 687060 < 1502876 :=
    Twins.estimate hn.large hn.hn14 r9 numeric9 common9
  clear * - h
  simp only [col53, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col54 : Row := ⟨⟨1,1,0,0⟩, ⟨691346,852255,0,0⟩, 1513717⟩

open Joint7120.Part0 in
theorem valid54 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col54.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 852255 + min (low 9 1000000 n 2) 691346 < 1513717 :=
    Twins.estimate hn.large hn.hn14 r5 numeric5 common5
  clear * - h
  simp only [col54, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col55 : Row := ⟨⟨1,1,0,0⟩, ⟨692620,853826,0,0⟩, 1514664⟩

open Joint0134.Part1 in
theorem valid55 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col55.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 853826 + min (low 9 1000000 n 2) 692620 < 1514664 :=
    Twins.estimate hn.large hn.hn14 r29 numeric29 common29
  clear * - h
  simp only [col55, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col56 : Row := ⟨⟨1,0,1,0⟩, ⟨763621,0,759889,0⟩, 1501202⟩

open Flip1206.Part2 in
theorem valid56 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col56.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 763621 + min (low 9 1000000 n 5) 759889 < 1501202 :=
    Twins.estimate hn.large hn.hn14 r24 numeric24 common24
  clear * - h
  simp only [col56, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col57 : Row := ⟨⟨1,0,1,0⟩, ⟨809886,0,707643,0⟩, 1514218⟩

open Flip2160.Part2 in
theorem valid57 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col57.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 809886 + min (low 9 1000000 n 5) 707643 < 1514218 :=
    Twins.estimate hn.large hn.hn14 r28 numeric28 common28
  clear * - h
  simp only [col57, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col58 : Row := ⟨⟨0,1,0,1⟩, ⟨0,958117,0,727643⟩, 1685760⟩

theorem valid58 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col58.holds (levels n) := by
  have h := Grid.edge (p:=3) (q:=7) (u:=958116) (v:=727642)
    hn.large hn.hn14 (by decide) (by decide) (by decide +kernel)
  clear * - h
  simp only [col58, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col59 : Row := ⟨⟨1,1,0,1⟩, ⟨659049,835656,0,769679⟩, 2262552⟩

theorem valid59 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col59.holds (levels n) := by
  have h := CommonPeaks.cut0 hn.large ((show 9 ≤ 14 by decide).trans hn.hn14)
  clear * - h
  simp only [col59, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col60 : Row := ⟨⟨1,1,0,1⟩, ⟨510724,958424,0,825861⟩, 2271700⟩

theorem valid60 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col60.holds (levels n) := by
  have h := CommonPeaks.second hn.large ((show 9 ≤ 14 by decide).trans hn.hn14)
  clear * - h
  simp only [col60, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col61 : Row := ⟨⟨0,1,1,0⟩, ⟨0,873646,487569,0⟩, 1360827⟩

theorem valid61 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col61.holds (levels n) := by
  have h := Grid.StrongerCross.cut0 hn.large ((show 9 ≤ 14 by decide).trans hn.hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear * - h
  simp only [col61, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col62 : Row := ⟨⟨0,1,1,0⟩, ⟨0,860789,514707,0⟩, 1373119⟩

theorem valid62 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col62.holds (levels n) := by
  have h := Grid.StrongerCross.cut2 hn.large ((show 9 ≤ 14 by decide).trans hn.hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear * - h
  simp only [col62, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col63 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,582684,818745⟩, 1399731⟩

theorem valid63 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col63.holds (levels n) := by
  have h := Grid.StrongerEast.cut5 hn.large ((show 9 ≤ 14 by decide).trans hn.hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear * - h
  simp only [col63, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col64 : Row := ⟨⟨0,1,1,0⟩, ⟨0,847789,524567,0⟩, 1370443⟩

theorem valid64 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col64.holds (levels n) := by
  have h := Grid.StrongerEast.cut6 hn.large ((show 9 ≤ 14 by decide).trans hn.hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear * - h
  simp only [col64, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col65 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,389744,942450⟩, 1330245⟩

theorem valid65 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col65.holds (levels n) := by
  have h := Grid.StrongerEast.cut7 hn.large ((show 9 ≤ 14 by decide).trans hn.hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear * - h
  simp only [col65, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col66 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,463510,890067⟩, 1352677⟩

theorem valid66 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col66.holds (levels n) := by
  have h := Grid.StrongerEast.cut9 hn.large ((show 9 ≤ 14 by decide).trans hn.hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear * - h
  simp only [col66, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col67 : Row := ⟨⟨0,1,1,0⟩, ⟨0,800190,588666,0⟩, 1387479⟩

theorem valid67 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col67.holds (levels n) := by
  have h := Grid.StrongerEast.cut10 hn.large ((show 9 ≤ 14 by decide).trans hn.hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear * - h
  simp only [col67, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col68 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,584461,812647⟩, 1395345⟩

theorem valid68 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col68.holds (levels n) := by
  have h := Grid.StrongerEast.cut13 hn.large ((show 9 ≤ 14 by decide).trans hn.hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear * - h
  simp only [col68, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col69 : Row := ⟨⟨0,1,1,0⟩, ⟨0,835426,537968,0⟩, 1371288⟩

theorem valid69 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col69.holds (levels n) := by
  have h := Grid.StrongerExtra.cut1 hn.large ((show 9 ≤ 14 by decide).trans hn.hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear * - h
  simp only [col69, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col70 : Row := ⟨⟨0,1,1,0⟩, ⟨0,878297,477910,0⟩, 1354430⟩

theorem valid70 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col70.holds (levels n) := by
  have h := Grid.StrongerPairs.cut0 hn.large ((show 9 ≤ 14 by decide).trans hn.hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear * - h
  simp only [col70, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col71 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,462149,901237⟩, 1361790⟩

theorem valid71 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col71.holds (levels n) := by
  have h := Grid.StrongerWest.cut7 hn.large ((show 9 ≤ 14 by decide).trans hn.hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear * - h
  simp only [col71, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col72 : Row := ⟨⟨0,1,1,0⟩, ⟨0,897564,450825,0⟩, 1345803⟩

theorem valid72 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col72.holds (levels n) := by
  have h := Grid.StrongerWest.cut8 hn.large ((show 9 ≤ 14 by decide).trans hn.hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear * - h
  simp only [col72, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def col73 : Row := ⟨⟨0,1,1,0⟩, ⟨0,871878,491261,0⟩, 1362608⟩

theorem valid73 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col73.holds (levels n) := by
  have h := Grid.StrongerWest.cut10 hn.large ((show 9 ≤ 14 by decide).trans hn.hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear * - h
  simp only [col73, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

end Erdos699.Peaks.Eight.Seven2071.Rows
