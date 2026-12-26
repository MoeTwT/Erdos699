module

public import Erdos699.NineDistinct
public import Erdos699.NinePoly164
public import Erdos699.NineGainScale
public import Erdos699.NineExtraRows1
public import Erdos699.NineExtraRows2
public import Erdos699.NineExtraRows3
public import Erdos699.NineExtraRows4
public import Erdos699.NineExtraRows5

/-!
# Five exclusions with distinct peak positions
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Portfolio
open Slots Fourteen

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private def profiles : List Multi.Profile :=
  [⟨P54.m,181,5187⟩, ⟨P99.m,289,9089⟩, ⟨P164.m,462,17878⟩]

private def edgesUsed := MoreEdges.edges ++ Multi.baseEdges

private def aux2041 : List Combine.Row := [Gain.cut0, Gain.cut2]

private def rows2041 : List Joint := [Nine.Rows.p9, Nine.Rows.s2, Nine.Rows.s4, Nine.Rows.s5, Nine.Rows.s8, Nine.Rows.u7, Nine.Rows.v1, Nine.Rows.v2, Nine.Rows.v3, Nine.Rows.v4]

private theorem valid2041 : Multi.Verified rows2041 :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p9_numeric, Nine.Rows.p9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s2_numeric, Nine.Rows.s2_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s4_numeric, Nine.Rows.s4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s5_numeric, Nine.Rows.s5_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s8_numeric, Nine.Rows.s8_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u7_numeric, Nine.Rows.u7_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v1_numeric, Nine.Rows.v1_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v2_numeric, Nine.Rows.v2_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v3_numeric, Nine.Rows.v3_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v4_numeric, Nine.Rows.v4_common⟩,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def tree2041 : Branch.Tree :=
  (.edge 43
   (.edge 243 (.edge 37 (.edge 100 .leaf .leaf) (.edge 45 .leaf (.edge 39 .leaf .leaf)))
    (.edge 248
     (.edge 100
      (.edge 21 (.edge 40 .leaf (.edge 102 .leaf .leaf))
       (.edge 102 (.edge 3 .leaf .leaf)
        (.edge 3
         (.edge 24
          (.edge 26 (.edge 47 .leaf (.cut 9 ⟨655491,264053,0,858703⟩ .leaf .leaf .leaf .leaf)) (.edge 47 .leaf (.cut 13 ⟨649043,810182,0,825018⟩ .leaf .leaf .leaf .leaf))) (.edge 47 .leaf (.cut 13 ⟨651320,807905,0,825018⟩ .leaf .leaf .leaf .leaf))) .leaf)))
      (.edge 49 (.edge 3 (.edge 131 (.edge 172 .leaf (.edge 25 .leaf .leaf)) .leaf) .leaf) (.edge 48 .leaf .leaf)))
     (.edge 51
      (.edge 21
       (.edge 40 (.edge 23 .leaf .leaf)
        (.edge 36
         (.edge 22 (.edge 102 (.cut 10 ⟨601900,258858,0,901860⟩ .leaf .leaf .leaf .leaf) .leaf) (.cut 14 ⟨592885,842857,0,892845⟩ .leaf .leaf .leaf .leaf))
         (.cut 10 ⟨601900,258858,0,901860⟩
          (.cut 14 ⟨562079,870260,0,896248⟩ (.cut 12 ⟨535301,216851,0,909293⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf (.cut 14 ⟨596288,870260,0,862039⟩ .leaf .leaf .leaf .leaf))))
       (.edge 13
        (.edge 36
         (.edge 56
          (.edge 22
           (.edge 102
            (.edge 35 (.cut 8 ⟨597146,251796,0,881164⟩ .leaf .leaf .leaf .leaf)
             (.edge 152 (.cut 8 ⟨602550,251796,0,878462⟩ .leaf .leaf .leaf .leaf) (.cut 8 ⟨610936,251796,0,874269⟩ .leaf .leaf .leaf .leaf)))
            (.edge 46 .leaf
             (.edge 47 (.cut 11 ⟨624045,258773,0,854296⟩ .leaf .leaf .leaf .leaf) (.cut 11 ⟨624051,258773,0,854293⟩ .leaf .leaf .leaf .leaf))))
           (.edge 35 .leaf (.edge 152 .leaf (.cut 8 ⟨610936,251796,0,874269⟩ .leaf .leaf .leaf .leaf))))
          (.edge 22
           (.edge 102
            (.edge 9 (.cut 11 ⟨614377,258773,0,859130⟩ .leaf .leaf .leaf .leaf)
             (.cut 8 ⟨631742,251796,0,863866⟩ .leaf .leaf .leaf (.cut 11 ⟨647709,258773,0,842464⟩ .leaf .leaf .leaf .leaf)))
            (.edge 46 .leaf
             (.edge 47
              (.cut 9 ⟨652819,264053,0,860039⟩ (.cut 11 ⟨628537,258773,0,852050⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 11 ⟨650259,258773,0,841189⟩ .leaf .leaf .leaf .leaf))
              (.cut 9 ⟨652825,264053,0,860036⟩ (.cut 11 ⟨628547,258773,0,852045⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 11 ⟨650261,258773,0,841188⟩ .leaf .leaf .leaf .leaf)))))
           (.edge 9 (.cut 11 ⟨614377,258773,0,859130⟩ .leaf .leaf .leaf .leaf)
            (.cut 8 ⟨631742,251796,0,863866⟩ .leaf .leaf .leaf (.cut 11 ⟨647709,258773,0,842464⟩ .leaf .leaf .leaf .leaf)))))
         (.edge 56
          (.edge 35 (.cut 14 ⟨590855,862857,0,874875⟩ .leaf .leaf .leaf .leaf)
           (.edge 152 (.cut 14 ⟨594561,863552,0,870474⟩ .leaf .leaf .leaf .leaf) (.cut 8 ⟨610936,251796,0,874269⟩ .leaf .leaf .leaf .leaf)))
          (.edge 9
           (.cut 14 ⟨604477,865664,0,858446⟩ .leaf (.cut 11 ⟨614377,258773,0,859130⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
           (.cut 14 ⟨604477,866478,0,857632⟩ .leaf (.cut 8 ⟨631742,251796,0,863866⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))))
        (.edge 3
         (.edge 56 .leaf
          (.edge 102
           (.edge 26
            (.edge 41 (.edge 9 .leaf (.cut 8 ⟨632388,251796,0,863543⟩ .leaf .leaf .leaf .leaf)) (.edge 9 .leaf (.cut 8 ⟨634408,251796,0,862533⟩ .leaf .leaf .leaf .leaf))) .leaf) .leaf)) .leaf)))
      (.edge 52
       (.edge 13
        (.edge 36
         (.edge 22
          (.edge 102
           (.edge 9
            (.edge 56 (.cut 8 ⟨612296,251796,0,873589⟩ .leaf .leaf .leaf .leaf) (.cut 11 ⟨614377,258773,0,859130⟩ .leaf .leaf .leaf .leaf))
            (.cut 8 ⟨631742,251796,0,863866⟩ .leaf .leaf .leaf (.cut 11 ⟨647709,258773,0,842464⟩ .leaf .leaf .leaf .leaf)))
           (.edge 46 .leaf
            (.edge 47
             (.cut 9 ⟨652819,264053,0,860039⟩ (.cut 11 ⟨628537,258773,0,852050⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 11 ⟨650259,258773,0,841189⟩ .leaf .leaf .leaf .leaf))
             (.cut 9 ⟨652825,264053,0,860036⟩ (.cut 11 ⟨628547,258773,0,852045⟩ .leaf .leaf .leaf .leaf) .leaf .leaf (.cut 11 ⟨650261,258773,0,841188⟩ .leaf .leaf .leaf .leaf)))))
          (.edge 9
           (.edge 56 (.cut 8 ⟨612296,251796,0,873589⟩ .leaf .leaf .leaf .leaf) (.cut 11 ⟨614377,258773,0,859130⟩ .leaf .leaf .leaf .leaf))
           (.cut 8 ⟨631742,251796,0,863866⟩ .leaf .leaf .leaf (.cut 11 ⟨647709,258773,0,842464⟩ .leaf .leaf .leaf .leaf))))
         (.edge 14
          (.edge 53
           (.edge 56 (.cut 8 ⟨612296,251796,0,873589⟩ .leaf .leaf .leaf .leaf)
            (.cut 14 ⟨604477,865664,0,858446⟩ .leaf (.cut 11 ⟨614377,258773,0,859130⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
           (.edge 56 (.cut 8 ⟨612296,251796,0,873589⟩ .leaf .leaf .leaf .leaf)
            (.edge 54 (.cut 14 ⟨602601,874602,0,851384⟩ .leaf .leaf .leaf .leaf) (.cut 14 ⟨604477,873523,0,850587⟩ .leaf .leaf .leaf .leaf))))
          (.edge 9
           (.edge 53
            (.edge 56 (.cut 8 ⟨612296,251796,0,873589⟩ .leaf .leaf .leaf .leaf)
             (.cut 14 ⟨604477,865664,0,858446⟩ .leaf (.cut 11 ⟨614377,258773,0,859130⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
            (.edge 56 (.cut 8 ⟨612296,251796,0,873589⟩ .leaf .leaf .leaf .leaf) (.cut 14 ⟨604477,868187,0,855923⟩ .leaf .leaf .leaf .leaf)))
           (.edge 53
            (.cut 14 ⟨604477,866478,0,857632⟩ .leaf (.cut 8 ⟨631742,251796,0,863866⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) (.cut 14 ⟨604477,869002,0,855108⟩ .leaf .leaf .leaf .leaf)))))
        (.edge 3
         (.edge 102
          (.edge 9 .leaf
           (.edge 26
            (.edge 41 (.cut 8 ⟨632388,251796,0,863543⟩ .leaf .leaf .leaf .leaf) (.cut 8 ⟨634408,251796,0,862533⟩ .leaf .leaf .leaf .leaf)) .leaf)) .leaf) .leaf)) (.edge 54 (.edge 12 .leaf .leaf) (.edge 13 .leaf .leaf))))))
   (.edge 170 (.edge 37 (.edge 100 .leaf (.edge 49 .leaf .leaf)) (.edge 250 .leaf .leaf))
    (.edge 180 (.edge 250 .leaf .leaf) (.edge 164 (.edge 62 (.edge 83 .leaf .leaf) .leaf) (.edge 1 .leaf .leaf)))))

private theorem checked2041 :
    Branch.checkWith profiles rows2041 ⟨2,0,4,1⟩ edgesUsed aux2041 tree2041 = true := by
  decide +kernel

private def aux4021 : List Combine.Row := [Gain.cut0, Gain.cut1, Gain.cut2, Gain.cut3, Gain.cut4, Gain.cut5, Gain.cut6, Gain.cut7, Gain.cut8, Gain.cut9]

private def rows4021 : List Joint := [Nine.Rows.p9, Nine.Rows.p10, Nine.Rows.s4, Nine.Rows.u1, Nine.Rows.v5]

private theorem valid4021 : Multi.Verified rows4021 :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p9_numeric, Nine.Rows.p9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p10_numeric, Nine.Rows.p10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s4_numeric, Nine.Rows.s4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u1_numeric, Nine.Rows.u1_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v5_numeric, Nine.Rows.v5_common⟩,
    by simp⟩⟩⟩⟩⟩

private def tree4021 : Branch.Tree :=
  (.edge 43
   (.edge 243
    (.edge 37 (.edge 100 (.edge 21 (.edge 40 .leaf .leaf) .leaf) (.edge 49 .leaf .leaf)) (.edge 45 (.edge 204 .leaf .leaf) (.edge 39 .leaf (.edge 8 .leaf .leaf))))
    (.edge 248
     (.edge 100
      (.edge 21 (.edge 40 .leaf (.edge 102 .leaf .leaf)) (.edge 102 (.edge 3 .leaf .leaf) (.edge 3 .leaf .leaf))) (.edge 49 (.edge 3 (.edge 131 .leaf .leaf) .leaf) (.edge 48 .leaf .leaf)))
     (.edge 51
      (.edge 21
       (.edge 40 .leaf
        (.edge 36 (.edge 22 (.edge 102 .leaf .leaf) .leaf)
         (.cut 11 ⟨585023,877791,0,903780⟩ (.cut 12 ⟨555132,880191,0,895964⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)))
       (.edge 13
        (.edge 36
         (.edge 56 .leaf
          (.edge 22
           (.edge 102 .leaf
            (.edge 46 .leaf
             (.edge 47 (.cut 10 ⟨604477,861945,0,862165⟩ .leaf .leaf .leaf .leaf) (.cut 10 ⟨604477,861950,0,862160⟩ .leaf .leaf .leaf .leaf)))) .leaf))
         (.edge 56
          (.edge 35 (.cut 10 ⟨590855,862857,0,874875⟩ .leaf .leaf .leaf .leaf) (.edge 152 (.cut 10 ⟨594561,863552,0,870474⟩ .leaf .leaf .leaf .leaf) .leaf))
          (.edge 9
           (.cut 10 ⟨604477,865664,0,858446⟩ .leaf .leaf .leaf (.cut 8 ⟨631163,828062,0,825018⟩ .leaf .leaf .leaf .leaf))
           (.cut 10 ⟨604477,866478,0,857632⟩ .leaf .leaf .leaf (.cut 17 ⟨556379,897877,0,845429⟩ .leaf .leaf .leaf .leaf))))) (.edge 3 (.edge 56 .leaf .leaf) .leaf)))
      (.edge 52
       (.edge 13
        (.edge 36
         (.edge 22
          (.edge 102 .leaf
           (.edge 46 .leaf
            (.edge 47 (.cut 10 ⟨604477,861945,0,862165⟩ .leaf .leaf .leaf .leaf) (.cut 10 ⟨604477,861950,0,862160⟩ .leaf .leaf .leaf .leaf)))) .leaf)
         (.edge 14
          (.edge 53
           (.edge 56 .leaf
            (.cut 10 ⟨604477,865664,0,858446⟩ .leaf .leaf .leaf (.cut 8 ⟨631163,828062,0,825018⟩ .leaf .leaf .leaf .leaf)))
           (.edge 56
            (.cut 10 ⟨595765,875765,0,857057⟩ .leaf .leaf .leaf (.cut 13 ⟨566465,912901,0,843877⟩ .leaf .leaf .leaf .leaf))
            (.edge 54
             (.cut 15 ⟨563909,888291,0,865074⟩ .leaf .leaf .leaf
              (.cut 14 ⟨564759,907753,0,846746⟩ .leaf .leaf .leaf (.combine 0 1 [(24,7),(48,8)])))
             (.cut 15 ⟨563909,888151,0,865214⟩ .leaf .leaf .leaf
              (.cut 14 ⟨564759,907542,0,846957⟩ .leaf .leaf .leaf (.cut 8 ⟨633667,828062,0,822514⟩ .leaf .leaf .leaf .leaf))))))
          (.edge 9
           (.edge 53
            (.edge 56 .leaf
             (.cut 10 ⟨604477,865664,0,858446⟩ .leaf .leaf .leaf (.cut 8 ⟨631163,828062,0,825018⟩ .leaf .leaf .leaf .leaf)))
            (.edge 56 .leaf
             (.cut 10 ⟨604477,868187,0,855923⟩ .leaf .leaf .leaf (.cut 8 ⟨631163,828062,0,825018⟩ .leaf .leaf .leaf .leaf))))
           (.edge 53
            (.cut 10 ⟨604477,866478,0,857632⟩ .leaf .leaf .leaf (.cut 17 ⟨556379,897877,0,845429⟩ .leaf .leaf .leaf .leaf))
            (.cut 10 ⟨604477,869002,0,855108⟩ .leaf .leaf .leaf (.cut 9 ⟨624036,903780,0,843760⟩ .leaf .leaf .leaf .leaf)))))) (.edge 3 (.edge 102 .leaf .leaf) .leaf)) (.edge 54 (.edge 12 .leaf .leaf) .leaf)))))
   (.edge 170
    (.edge 37 (.edge 100 (.edge 152 .leaf .leaf) (.edge 49 .leaf .leaf))
     (.edge 250 (.edge 204 .leaf .leaf) (.edge 39 (.edge 57 .leaf .leaf) (.edge 57 .leaf .leaf))))
    (.edge 180
     (.edge 250 (.edge 211 .leaf .leaf) (.edge 60 (.edge 39 .leaf .leaf) (.edge 208 .leaf .leaf))) (.edge 164 .leaf .leaf))))

private theorem checked4021 :
    Branch.checkWith profiles rows4021 ⟨4,0,2,1⟩ edgesUsed aux4021 tree4021 = true := by
  decide +kernel

private def rows3210 : List Joint := [Nine.Rows.p4, Nine.Rows.s4, Nine.Rows.u2, Nine.Rows.u10, Nine.Rows.u11, Nine.Rows.u12, Nine.Rows.v6, Nine.Rows.v7, Nine.Rows.v8, Nine.Rows.v9, Nine.Rows.v10, Nine.Rows.v11, Nine.Rows.v12, Nine.Rows.v13, Nine.Rows.v14, Nine.Rows.v15, Nine.Rows.v16, Nine.Rows.v17, Nine.Rows.v18, Nine.Rows.v19, Nine.Rows.v20, Nine.Rows.v21, Nine.Rows.v22, Nine.Rows.v23, Nine.Rows.v24, Nine.Rows.v25, Nine.Rows.v26, Nine.Rows.v27, Nine.Rows.v28, Nine.Rows.v29, Nine.Rows.v30, Nine.Rows.v31, Nine.Rows.v32, Nine.Rows.v33, Nine.Rows.v34, Nine.Rows.v35, Nine.Rows.v36, Nine.Rows.v37, Nine.Rows.v38, Nine.Rows.v39, Nine.Rows.v40, Nine.Rows.v41, Nine.Rows.v42, Nine.Rows.v43, Nine.Rows.v44, Nine.Rows.v45, Nine.Rows.v46, Nine.Rows.v47, Nine.Rows.v48, Nine.Rows.v49, Nine.Rows.v50, Nine.Rows.v51, Nine.Rows.v52, Nine.Rows.v53]

private theorem valid3210 : Multi.Verified rows3210 :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p4_numeric, Nine.Rows.p4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s4_numeric, Nine.Rows.s4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u2_numeric, Nine.Rows.u2_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u10_numeric, Nine.Rows.u10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u11_numeric, Nine.Rows.u11_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u12_numeric, Nine.Rows.u12_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v6_numeric, Nine.Rows.v6_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v7_numeric, Nine.Rows.v7_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v8_numeric, Nine.Rows.v8_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v9_numeric, Nine.Rows.v9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v10_numeric, Nine.Rows.v10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v11_numeric, Nine.Rows.v11_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v12_numeric, Nine.Rows.v12_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v13_numeric, Nine.Rows.v13_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v14_numeric, Nine.Rows.v14_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v15_numeric, Nine.Rows.v15_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v16_numeric, Nine.Rows.v16_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v17_numeric, Nine.Rows.v17_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v18_numeric, Nine.Rows.v18_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v19_numeric, Nine.Rows.v19_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v20_numeric, Nine.Rows.v20_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v21_numeric, Nine.Rows.v21_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v22_numeric, Nine.Rows.v22_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v23_numeric, Nine.Rows.v23_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v24_numeric, Nine.Rows.v24_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v25_numeric, Nine.Rows.v25_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v26_numeric, Nine.Rows.v26_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v27_numeric, Nine.Rows.v27_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v28_numeric, Nine.Rows.v28_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v29_numeric, Nine.Rows.v29_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v30_numeric, Nine.Rows.v30_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v31_numeric, Nine.Rows.v31_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v32_numeric, Nine.Rows.v32_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v33_numeric, Nine.Rows.v33_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v34_numeric, Nine.Rows.v34_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v35_numeric, Nine.Rows.v35_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v36_numeric, Nine.Rows.v36_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v37_numeric, Nine.Rows.v37_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v38_numeric, Nine.Rows.v38_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v39_numeric, Nine.Rows.v39_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v40_numeric, Nine.Rows.v40_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v41_numeric, Nine.Rows.v41_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v42_numeric, Nine.Rows.v42_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v43_numeric, Nine.Rows.v43_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v44_numeric, Nine.Rows.v44_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v45_numeric, Nine.Rows.v45_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v46_numeric, Nine.Rows.v46_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v47_numeric, Nine.Rows.v47_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v48_numeric, Nine.Rows.v48_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v49_numeric, Nine.Rows.v49_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v50_numeric, Nine.Rows.v50_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v51_numeric, Nine.Rows.v51_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v52_numeric, Nine.Rows.v52_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v53_numeric, Nine.Rows.v53_common⟩,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def tree3210 : Branch.Tree :=
  (.edge 43
   (.edge 243
    (.edge 37
     (.edge 100 (.edge 21 (.edge 40 .leaf (.edge 102 .leaf .leaf)) (.edge 102 .leaf .leaf)) (.edge 49 .leaf (.edge 151 .leaf .leaf)))
     (.edge 45 (.edge 204 (.edge 57 .leaf (.edge 27 .leaf .leaf)) .leaf)
      (.edge 39
       (.edge 57 .leaf
        (.edge 10 (.edge 28 (.edge 18 (.combine 1 1 [(15,13),(12,14),(80,15)]) .leaf) .leaf) (.edge 18 (.combine 1 1 [(12,9),(80,10)]) (.combine 1 1 [(12,11),(80,12)]))))
       (.edge 8 (.edge 57 (.edge 202 .leaf .leaf) .leaf)
        (.edge 133
         (.edge 202
          (.edge 242
           (.edge 44
            (.cut 3 ⟨684471,695134,509176,0⟩
             (.cut 26 ⟨676393,726004,537703,0⟩ .leaf (.combine 1 2 [(122,44),(92,45)]) .leaf .leaf) .leaf .leaf .leaf) .leaf) .leaf) .leaf) (.edge 31 .leaf (.edge 57 .leaf .leaf)))))))
    (.edge 248
     (.edge 100
      (.edge 21
       (.edge 40 (.edge 23 .leaf .leaf)
        (.edge 102
         (.cut 21 ⟨609684,809665,374259,0⟩
          (.cut 22 ⟨594469,820877,392469,0⟩
           (.cut 47 ⟨567946,805015,353797,0⟩ (.combine 1 2 [(122,51),(92,52)]) .leaf .leaf .leaf)
           (.cut 47 ⟨585195,796390,353797,0⟩ (.combine 1 2 [(122,51),(92,53)]) (.combine 1 2 [(122,32),(92,47)]) .leaf .leaf) .leaf .leaf)
          (.cut 36 ⟨612506,786061,375136,0⟩
           (.cut 31 ⟨596196,793355,369554,0⟩ .leaf (.cut 47 ⟨605425,786275,353797,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
           (.cut 18 ⟨630246,780196,396597,0⟩ (.cut 55 ⟨610890,766705,365576,0⟩ .leaf .leaf .leaf .leaf) (.cut 51 ⟨0,0,533768,930746⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf) .leaf .leaf)
         (.edge 47 .leaf
          (.cut 21 ⟨609684,809665,374259,0⟩ (.combine 1 2 [(122,29),(92,30)]) (.combine 1 2 [(122,29),(92,31)]) .leaf .leaf))))
       (.edge 102
        (.edge 3
         (.edge 56
          (.edge 35
           (.cut 21 ⟨610998,809008,374259,0⟩ (.cut 22 ⟨595345,820439,392469,0⟩ .leaf .leaf .leaf .leaf) (.cut 36 ⟨614258,785185,375136,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
           (.edge 152
            (.cut 21 ⟨613004,808005,374259,0⟩ (.combine 1 2 [(122,32),(92,33)]) (.combine 1 2 [(122,32),(68,34),(92,31)]) .leaf .leaf)
            (.cut 21 ⟨616330,806342,374259,0⟩ .leaf (.combine 1 2 [(122,32),(68,35),(92,36)]) .leaf .leaf)))
          (.edge 24
           (.edge 9 (.cut 21 ⟨624350,802332,374259,0⟩ .leaf .leaf .leaf .leaf)
            (.edge 26 (.cut 18 ⟨626479,782080,396597,0⟩ .leaf .leaf .leaf .leaf) (.cut 18 ⟨626479,782080,396597,0⟩ .leaf .leaf .leaf .leaf)))
           (.edge 9 (.cut 18 ⟨626479,782080,396597,0⟩ .leaf .leaf .leaf .leaf) (.cut 18 ⟨626479,782080,396597,0⟩ .leaf .leaf .leaf .leaf)))) (.edge 9 .leaf .leaf))
        (.edge 3
         (.edge 24
          (.edge 26
           (.edge 47 .leaf
            (.cut 18 ⟨626479,782080,396597,0⟩ (.cut 31 ⟨587894,797506,369554,0⟩ .leaf .leaf .leaf .leaf) (.cut 23 ⟨656904,765875,392469,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
           (.edge 47 .leaf
            (.cut 18 ⟨626479,782080,396597,0⟩ (.cut 31 ⟨588454,797226,369554,0⟩ .leaf .leaf .leaf .leaf) (.cut 17 ⟨645303,753050,398377,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)))
          (.edge 47 .leaf
           (.cut 18 ⟨626479,782080,396597,0⟩ (.cut 31 ⟨590158,796374,369554,0⟩ .leaf .leaf .leaf .leaf) (.cut 17 ⟨646488,752457,398377,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))) .leaf)))
      (.edge 49
       (.edge 3
        (.edge 131
         (.edge 172 .leaf
          (.edge 25 (.cut 18 ⟨629546,780546,396597,0⟩ .leaf .leaf .leaf .leaf)
           (.edge 24 (.edge 26 (.combine 1 2 [(92,20)]) (.combine 1 2 [(92,20)])) (.combine 1 2 [(92,20)])))) .leaf) (.edge 131 .leaf .leaf))
       (.edge 48
        (.edge 3
         (.edge 15
          (.edge 151 (.combine 1 2 [(122,16),(92,17)]) (.edge 37 .leaf (.combine 1 2 [(92,17)])))
          (.edge 16 (.cut 17 ⟨652466,749468,398377,0⟩ .leaf .leaf .leaf .leaf) (.combine 1 2 [(92,18)])))
         (.edge 151 (.edge 242 (.combine 1 1 [(95,16),(68,4),(12,19)]) .leaf) (.edge 242 (.edge 37 .leaf (.combine 1 1 [(68,4),(12,19)])) .leaf))) (.edge 3 .leaf .leaf))))
     (.edge 51
      (.edge 21
       (.edge 40 (.edge 23 .leaf .leaf)
        (.edge 36
         (.edge 22
          (.edge 102
           (.cut 28 ⟨589806,829807,382604,0⟩
            (.cut 39 ⟨549736,836043,356905,0⟩ (.cut 49 ⟨525212,851588,336600,0⟩ .leaf .leaf .leaf .leaf)
             (.cut 41 ⟨578273,824510,371446,0⟩ (.cut 53 ⟨552609,810379,339374,0⟩ .leaf .leaf .leaf .leaf) (.cut 53 ⟨567985,802691,339374,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf)
            (.cut 31 ⟨598504,792201,369554,0⟩
             (.cut 47 ⟨571789,803093,353797,0⟩ (.combine 1 2 [(122,51),(92,56)]) .leaf .leaf .leaf)
             (.cut 48 ⟨623330,779420,370143,0⟩ (.cut 55 ⟨608641,767830,365576,0⟩ .leaf .leaf .leaf .leaf) (.cut 51 ⟨0,0,533768,930746⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf) .leaf .leaf) .leaf)
          (.cut 28 ⟨583160,833130,382604,0⟩
           (.cut 39 ⟨538660,841581,356905,0⟩ (.combine 1 2 [(92,42)]) (.combine 1 2 [(92,43)]) .leaf .leaf)
           (.cut 31 ⟨596288,793309,369554,0⟩ (.cut 47 ⟨568097,804939,353797,0⟩ .leaf .leaf .leaf .leaf)
            (.cut 48 ⟨622590,779790,370143,0⟩ .leaf (.combine 1 2 [(68,54),(92,55)]) .leaf .leaf) .leaf .leaf) .leaf .leaf))
         (.cut 7 ⟨578979,852950,379647,0⟩
          (.cut 38 ⟨533945,865049,341600,0⟩ (.cut 46 ⟨489039,865177,317611,0⟩ .leaf .leaf .leaf .leaf) (.cut 50 ⟨547661,833731,341073,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
          (.cut 40 ⟨598175,815014,372934,0⟩ (.cut 33 ⟨570535,825311,355837,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf)))
       (.edge 13
        (.edge 36
         (.edge 56
          (.edge 22
           (.edge 102
            (.edge 35
             (.cut 28 ⟨591120,829150,382604,0⟩
              (.cut 39 ⟨550612,835605,356905,0⟩ (.combine 1 2 [(122,32),(92,46)]) .leaf .leaf .leaf)
              (.cut 31 ⟨600256,791325,369554,0⟩ (.combine 1 2 [(122,32),(92,30)]) .leaf .leaf .leaf) .leaf .leaf)
             (.edge 152
              (.cut 28 ⟨593126,828147,382604,0⟩ (.cut 39 ⟨551950,834936,356905,0⟩ .leaf .leaf .leaf .leaf) (.cut 31 ⟨602930,789988,369554,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
              (.cut 28 ⟨596452,826484,382604,0⟩ (.cut 39 ⟨554168,833827,356905,0⟩ .leaf .leaf .leaf .leaf) (.cut 31 ⟨607366,787770,369554,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))) (.edge 46 .leaf .leaf))
           (.edge 35
            (.cut 28 ⟨584472,832474,382604,0⟩ (.cut 39 ⟨539534,841144,356905,0⟩ .leaf .leaf .leaf .leaf) (.cut 31 ⟨598040,792433,369554,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
            (.edge 152
             (.cut 28 ⟨586480,831470,382604,0⟩ (.combine 1 2 [(92,38)]) (.cut 31 ⟨600716,791095,369554,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf) (.cut 28 ⟨589806,829807,382604,0⟩ .leaf .leaf .leaf .leaf))))
          (.edge 22
           (.edge 102
            (.edge 9
             (.cut 28 ⟨604472,822474,382604,0⟩ .leaf (.cut 36 ⟨618634,782997,375136,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
             (.cut 28 ⟨611806,818807,382604,0⟩ .leaf (.cut 18 ⟨630414,780112,396597,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)) (.edge 46 .leaf .leaf))
           (.edge 9 (.cut 28 ⟨597826,825797,382604,0⟩ .leaf .leaf .leaf .leaf) (.cut 28 ⟨605160,822130,382604,0⟩ .leaf .leaf .leaf .leaf))))
         (.edge 56
          (.edge 35
           (.cut 7 ⟨580293,852293,379647,0⟩ (.cut 38 ⟨534821,864611,341600,0⟩ .leaf .leaf .leaf .leaf) (.cut 40 ⟨599925,814139,372934,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
           (.edge 152 (.cut 8 ⟨582195,851187,379234,0⟩ .leaf .leaf .leaf .leaf) (.cut 24 ⟨585086,849088,377493,0⟩ .leaf .leaf .leaf .leaf)))
          (.edge 9 (.cut 24 ⟨593106,845078,377493,0⟩ .leaf .leaf .leaf .leaf) (.cut 24 ⟨600440,841411,377493,0⟩ .leaf .leaf .leaf .leaf))))
        (.edge 3
         (.edge 56
          (.edge 102
           (.edge 35
            (.cut 22 ⟨607151,814536,392469,0⟩ (.cut 40 ⟨583857,822173,372934,0⟩ .leaf .leaf .leaf .leaf) (.cut 31 ⟨609998,786454,369554,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
            (.edge 152
             (.cut 22 ⟨609157,813533,392469,0⟩ (.combine 1 2 [(122,32),(92,39)]) (.cut 31 ⟨612674,785116,369554,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)
             (.cut 22 ⟨612485,811869,392469,0⟩ .leaf (.combine 1 2 [(122,32),(68,35),(92,36)]) .leaf .leaf))) .leaf)
          (.edge 102
           (.edge 26
            (.edge 41
             (.edge 9 (.cut 21 ⟨618102,805456,374259,0⟩ .leaf .leaf .leaf .leaf) (.cut 27 ⟨626097,801482,374335,0⟩ .leaf .leaf .leaf .leaf))
             (.edge 9 (.cut 21 ⟨619824,804595,374259,0⟩ .leaf .leaf .leaf .leaf) (.cut 27 ⟨629839,799611,374335,0⟩ .leaf .leaf .leaf .leaf)))
            (.edge 24
             (.edge 9 (.cut 21 ⟨624912,802051,374259,0⟩ .leaf .leaf .leaf .leaf) (.cut 18 ⟨626479,782080,396597,0⟩ .leaf .leaf .leaf .leaf))
             (.edge 9 (.cut 18 ⟨626479,782080,396597,0⟩ .leaf .leaf .leaf .leaf) (.cut 18 ⟨626479,782080,396597,0⟩ .leaf .leaf .leaf .leaf))))
           (.edge 26 (.edge 41 .leaf (.edge 46 (.edge 47 .leaf (.combine 1 2 [(92,20)])) .leaf))
            (.edge 24 (.edge 47 .leaf (.combine 1 2 [(92,20)])) (.edge 47 .leaf (.combine 1 2 [(92,20)])))))) (.edge 9 .leaf .leaf))))
      (.edge 52
       (.edge 13
        (.edge 36
         (.edge 22
          (.edge 102
           (.edge 9
            (.edge 56
             (.cut 28 ⟨596452,826484,382604,0⟩ (.cut 39 ⟨554168,833827,356905,0⟩ .leaf .leaf .leaf .leaf) (.combine 1 2 [(122,32),(68,37),(92,27)]) .leaf .leaf)
             (.cut 28 ⟨604472,822474,382604,0⟩ .leaf (.cut 36 ⟨618634,782997,375136,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf))
            (.cut 28 ⟨611806,818807,382604,0⟩ .leaf (.cut 18 ⟨630414,780112,396597,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf)) (.edge 46 .leaf .leaf))
          (.edge 9
           (.edge 56 (.cut 28 ⟨589806,829807,382604,0⟩ .leaf .leaf .leaf .leaf) (.cut 28 ⟨597826,825797,382604,0⟩ .leaf .leaf .leaf .leaf)) (.cut 28 ⟨605160,822130,382604,0⟩ .leaf .leaf .leaf .leaf)))
         (.edge 14
          (.edge 53
           (.edge 56 (.cut 24 ⟨585086,849088,377493,0⟩ .leaf .leaf .leaf .leaf) (.cut 24 ⟨593106,845078,377493,0⟩ .leaf .leaf .leaf .leaf))
           (.edge 56 (.cut 6 ⟨571609,851611,360706,0⟩ .leaf .leaf .leaf .leaf)
            (.edge 54 (.cut 25 ⟨580432,852434,380208,0⟩ .leaf .leaf .leaf .leaf) (.cut 25 ⟨583306,850997,380208,0⟩ .leaf .leaf .leaf .leaf))))
          (.edge 9
           (.edge 53
            (.edge 56 (.cut 24 ⟨585086,849088,377493,0⟩ .leaf .leaf .leaf .leaf) (.cut 24 ⟨593106,845078,377493,0⟩ .leaf .leaf .leaf .leaf))
            (.edge 56 (.cut 25 ⟨582402,851449,380208,0⟩ .leaf .leaf .leaf .leaf) (.cut 7 ⟨590281,847299,379647,0⟩ .leaf .leaf .leaf .leaf)))
           (.edge 53 (.cut 24 ⟨600440,841411,377493,0⟩ .leaf .leaf .leaf .leaf) (.cut 7 ⟨597615,843632,379647,0⟩ .leaf .leaf .leaf .leaf)))))
        (.edge 3
         (.edge 102
          (.edge 9
           (.edge 56
            (.cut 22 ⟨612485,811869,392469,0⟩ .leaf (.combine 1 2 [(122,32),(68,37),(92,36)]) .leaf .leaf) (.cut 21 ⟨618102,805456,374259,0⟩ .leaf .leaf .leaf .leaf))
           (.edge 26
            (.edge 41 (.cut 27 ⟨626097,801482,374335,0⟩ .leaf .leaf .leaf .leaf) (.cut 27 ⟨629839,799611,374335,0⟩ .leaf .leaf .leaf .leaf))
            (.edge 24 (.cut 18 ⟨626479,782080,396597,0⟩ .leaf .leaf .leaf .leaf) (.cut 18 ⟨626479,782080,396597,0⟩ .leaf .leaf .leaf .leaf))))
          (.edge 26 (.edge 41 .leaf (.edge 46 (.edge 47 .leaf (.combine 1 2 [(92,20)])) .leaf))
           (.edge 24 (.edge 47 .leaf (.combine 1 2 [(92,20)])) (.edge 47 .leaf (.combine 1 2 [(92,20)]))))) .leaf)) .leaf))))
   (.edge 170
    (.edge 37
     (.edge 100 (.edge 152 (.edge 40 .leaf (.edge 102 .leaf .leaf)) (.edge 47 .leaf .leaf)) (.edge 49 .leaf .leaf))
     (.edge 250 (.edge 204 (.edge 57 .leaf (.edge 18 (.edge 27 .leaf .leaf) .leaf)) .leaf)
      (.edge 39
       (.edge 57 .leaf
        (.edge 18
         (.edge 10 (.edge 28 (.edge 45 .leaf (.combine 1 1 [(15,13),(12,14),(80,15)])) .leaf) (.combine 1 1 [(12,9),(80,10)])) (.edge 60 (.combine 1 1 [(12,11),(80,12)]) .leaf))) (.edge 57 (.edge 202 .leaf .leaf) (.edge 8 .leaf .leaf)))))
    (.edge 180
     (.edge 250 (.edge 211 (.edge 204 (.edge 27 .leaf .leaf) .leaf) .leaf)
      (.edge 60
       (.edge 39 (.edge 10 (.edge 28 .leaf .leaf) (.edge 18 (.combine 1 1 [(12,9),(80,10)]) .leaf)) (.edge 8 .leaf .leaf)) (.edge 208 (.edge 8 (.edge 39 .leaf .leaf) .leaf) (.edge 66 .leaf .leaf)))) (.edge 164 (.edge 62 (.edge 83 .leaf .leaf) .leaf) (.edge 1 .leaf .leaf)))))

private theorem checked3210 :
    Branch.checkWith profiles rows3210 ⟨3,2,1,0⟩ edgesUsed [] tree3210 = true := by
  decide +kernel

private def rows0213 : List Joint := [Nine.Rows.p6, Nine.Rows.s4, Nine.Rows.u1, Nine.Rows.u2, Nine.Rows.u5, Nine.Rows.u6, Nine.Rows.v54, Nine.Rows.v55, Nine.Rows.v56, Nine.Rows.v57, Nine.Rows.v58, Nine.Rows.v59, Nine.Rows.v60, Nine.Rows.v61, Nine.Rows.v62, Nine.Rows.v63, Nine.Rows.v64, Nine.Rows.v65, Nine.Rows.v66, Nine.Rows.v67, Nine.Rows.v68, Nine.Rows.v69, Nine.Rows.v70, Nine.Rows.v71]

private theorem valid0213 : Multi.Verified rows0213 :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p6_numeric, Nine.Rows.p6_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s4_numeric, Nine.Rows.s4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u1_numeric, Nine.Rows.u1_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u2_numeric, Nine.Rows.u2_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u5_numeric, Nine.Rows.u5_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u6_numeric, Nine.Rows.u6_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v54_numeric, Nine.Rows.v54_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v55_numeric, Nine.Rows.v55_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v56_numeric, Nine.Rows.v56_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v57_numeric, Nine.Rows.v57_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v58_numeric, Nine.Rows.v58_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v59_numeric, Nine.Rows.v59_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v60_numeric, Nine.Rows.v60_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v61_numeric, Nine.Rows.v61_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v62_numeric, Nine.Rows.v62_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v63_numeric, Nine.Rows.v63_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v64_numeric, Nine.Rows.v64_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v65_numeric, Nine.Rows.v65_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v66_numeric, Nine.Rows.v66_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v67_numeric, Nine.Rows.v67_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v68_numeric, Nine.Rows.v68_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v69_numeric, Nine.Rows.v69_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v70_numeric, Nine.Rows.v70_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v71_numeric, Nine.Rows.v71_common⟩,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def tree0213 : Branch.Tree :=
  (.edge 43
   (.edge 243
    (.edge 37 (.edge 100 (.edge 21 .leaf .leaf) (.edge 49 .leaf .leaf))
     (.edge 45 (.edge 204 (.edge 57 .leaf .leaf) .leaf)
      (.edge 39 (.edge 57 .leaf (.edge 10 .leaf .leaf)) (.edge 8 .leaf (.edge 133 .leaf .leaf)))))
    (.edge 248
     (.edge 100 (.edge 21 .leaf (.edge 102 .leaf .leaf))
      (.edge 49 (.edge 3 (.edge 131 .leaf .leaf) .leaf) (.edge 48 (.edge 3 (.edge 15 .leaf .leaf) .leaf) .leaf))) (.edge 51 (.edge 21 .leaf .leaf) (.edge 52 (.edge 13 .leaf .leaf) .leaf))))
   (.edge 170
    (.edge 37 (.edge 100 (.edge 152 .leaf .leaf) (.edge 49 .leaf (.edge 151 .leaf .leaf)))
     (.edge 250 (.edge 204 (.edge 57 .leaf .leaf) .leaf)
      (.edge 39 (.edge 57 .leaf (.edge 18 (.edge 10 .leaf .leaf) .leaf))
       (.edge 57 (.edge 202 (.cut 17 ⟨719006,524015,737006,429703⟩ .leaf .leaf .leaf .leaf) .leaf) .leaf))))
    (.edge 180
     (.edge 250 (.edge 211 (.edge 204 .leaf .leaf) .leaf)
      (.edge 60 (.edge 39 (.edge 10 .leaf .leaf) .leaf)
       (.edge 208 .leaf
        (.edge 66 .leaf
         (.edge 8 .leaf
          (.edge 19 (.edge 20 (.combine 2 2 [(252,17),(43,8)]) (.combine 2 2 [(252,17),(43,8)])) (.edge 31 (.combine 2 2 [(252,17),(43,8)]) (.combine 2 2 [(252,17),(43,8)]))))))))
     (.edge 164
      (.edge 62
       (.edge 83
        (.edge 66 .leaf
         (.edge 19
          (.edge 20
           (.edge 161 (.edge 8 (.combine 2 2 [(252,15),(43,8)]) (.combine 2 2 [(252,15),(43,8)])) (.edge 63 (.combine 2 2 [(252,17),(43,8)]) (.combine 2 2 [(252,17),(43,8)])))
           (.edge 161 (.combine 2 2 [(252,15),(43,8)]) (.edge 63 (.combine 2 2 [(252,17),(43,8)]) (.combine 2 2 [(252,17),(43,8)]))))
          (.edge 161
           (.edge 31 (.cut 17 ⟨734872,524015,721140,429703⟩ .leaf .leaf .leaf .leaf) (.cut 17 ⟨735534,524015,720478,429703⟩ .leaf .leaf .leaf .leaf)) (.edge 63 (.combine 2 2 [(1,4),(252,17),(43,8)]) (.combine 2 2 [(252,17),(43,8)])))))
        (.edge 66 .leaf
         (.edge 95
          (.edge 231 (.edge 230 (.combine 2 2 [(252,17),(43,8)]) (.combine 2 2 [(252,12),(43,18)])) (.combine 2 2 [(1,9),(252,12),(43,13)]))
          (.edge 121
           (.edge 97
            (.edge 108
             (.edge 94 (.combine 2 2 [(1,9),(252,12),(43,23)]) (.combine 2 2 [(1,9),(252,12),(43,24)])) (.combine 2 2 [(1,9),(252,12),(43,22)])) (.combine 2 2 [(1,9),(252,12),(43,19)])) (.combine 2 2 [(1,9),(252,12),(43,5)])))))
       (.edge 67
        (.edge 66 .leaf
         (.edge 111
          (.edge 237 (.combine 2 2 [(1,9),(252,12),(43,5)]) (.combine 2 2 [(1,9),(252,12),(43,5)]))
          (.edge 233
           (.edge 123 (.combine 2 2 [(1,9),(252,12),(43,5)]) (.combine 2 2 [(1,9),(252,12),(43,5)]))
           (.edge 110 (.combine 2 2 [(1,9),(252,12),(43,5)])
            (.edge 143 (.combine 2 2 [(1,9),(252,12),(43,5)]) (.combine 2 2 [(1,9),(252,12),(43,5)]))))))
        (.edge 77
         (.edge 167
          (.edge 110
           (.edge 111
            (.edge 237 (.combine 2 2 [(1,9),(252,12),(43,5)]) (.combine 2 2 [(1,9),(252,12),(43,5)])) (.combine 2 2 [(1,9),(252,12),(43,5)]))
           (.edge 143 (.combine 2 2 [(1,9),(252,12),(43,5)]) (.combine 2 2 [(1,9),(252,10),(43,5)])))
          (.edge 113 (.cut 12 ⟨813041,485224,647395,464103⟩ .leaf .leaf .leaf .leaf) (.cut 12 ⟨818088,485224,642348,464103⟩ .leaf .leaf .leaf .leaf)))
         (.edge 29
          (.edge 30 (.cut 12 ⟨823046,485224,637390,464103⟩ .leaf .leaf .leaf .leaf) (.combine 2 2 [(1,14),(252,15),(43,16)]))
          (.edge 17
           (.edge 0 (.combine 2 2 [(1,20),(252,15),(43,5)])
            (.edge 61 (.combine 2 2 [(252,15),(43,5)]) (.cut 10 ⟨842588,466136,628953,481624⟩ .leaf .leaf .leaf .leaf)))
           (.edge 61 (.combine 2 2 [(252,15),(43,5)])
            (.edge 2 (.cut 10 ⟨844088,466136,627453,481624⟩ .leaf .leaf .leaf .leaf) (.cut 10 ⟨844578,466136,626963,481624⟩ .leaf .leaf .leaf .leaf))))))))
      (.edge 1
       (.edge 67
        (.edge 66 .leaf
         (.edge 233
          (.edge 123 (.combine 2 2 [(1,9),(252,10),(43,11)]) (.combine 2 2 [(1,9),(252,10),(43,11)])) (.combine 2 2 [(1,9),(252,10),(43,11)])))
        (.edge 6
         (.edge 2
          (.edge 29
           (.edge 30 (.cut 10 ⟨839100,466136,632441,481624⟩ .leaf .leaf .leaf .leaf) (.combine 2 2 [(1,14),(252,15),(43,21)]))
           (.edge 0 (.combine 2 2 [(1,20),(252,15),(43,5)])
            (.edge 17 (.cut 10 ⟨851600,466136,619941,481624⟩ .leaf .leaf .leaf .leaf) (.cut 10 ⟨853100,466136,618441,481624⟩ .leaf .leaf .leaf .leaf))))
          (.edge 65 (.cut 10 ⟨857085,466136,614456,481624⟩ .leaf .leaf .leaf .leaf)
           (.edge 5 (.cut 15 ⟨873749,566468,613270,501676⟩ .leaf .leaf .leaf .leaf) (.cut 15 ⟨874749,566468,612270,501676⟩ .leaf .leaf .leaf .leaf))))
         (.edge 4
          (.edge 65 (.cut 10 ⟨857085,466136,614456,481624⟩ .leaf .leaf .leaf .leaf)
           (.edge 5 (.cut 15 ⟨873749,566468,613270,501676⟩ .leaf .leaf .leaf .leaf) (.cut 15 ⟨876249,566468,610770,501676⟩ .leaf .leaf .leaf .leaf)))
          (.edge 5 (.cut 15 ⟨886835,566468,600184,501676⟩ .leaf .leaf .leaf .leaf)
           (.edge 7 (.cut 15 ⟨893504,566468,593515,501676⟩ .leaf .leaf .leaf .leaf) (.cut 25 ⟨903796,428459,596145,517436⟩ .leaf .leaf .leaf .leaf)))))) (.edge 64 .leaf .leaf))))))

private theorem checked0213 :
    Branch.checkWith profiles rows0213 ⟨0,2,1,3⟩ edgesUsed [] tree0213 = true := by
  decide +kernel

private def rows1302 : List Joint := [Nine.Rows.p9, Nine.Rows.s4, Nine.Rows.u2, Nine.Rows.u7, Nine.Rows.v13, Nine.Rows.v72, Nine.Rows.v73, Nine.Rows.v74, Nine.Rows.v9, Nine.Rows.v10, Nine.Rows.v75, Nine.Rows.v76, Nine.Rows.v77, Nine.Rows.v12, Nine.Rows.v78, Nine.Rows.v79, Nine.Rows.v80, Nine.Rows.v57, Nine.Rows.v81, Nine.Rows.v82, Nine.Rows.v83, Nine.Rows.v84, Nine.Rows.v55, Nine.Rows.v85, Nine.Rows.v60, Nine.Rows.v86, Nine.Rows.v87, Nine.Rows.v62, Nine.Rows.v88, Nine.Rows.v89, Nine.Rows.v90, Nine.Rows.v91, Nine.Rows.v92, Nine.Rows.v93, Nine.Rows.v94, Nine.Rows.v95, Nine.Rows.v96, Nine.Rows.v97, Nine.Rows.v98, Nine.Rows.v99, Nine.Rows.v100, Nine.Rows.v71, Nine.Rows.v101, Nine.Rows.v102, Nine.Rows.v103, Nine.Rows.v104, Nine.Rows.v105, Nine.Rows.v106, Nine.Rows.v107, Nine.Rows.v41, Nine.Rows.v108]

private theorem valid1302 : Multi.Verified rows1302 :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p9_numeric, Nine.Rows.p9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s4_numeric, Nine.Rows.s4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u2_numeric, Nine.Rows.u2_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.u7_numeric, Nine.Rows.u7_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v13_numeric, Nine.Rows.v13_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v72_numeric, Nine.Rows.v72_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v73_numeric, Nine.Rows.v73_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v74_numeric, Nine.Rows.v74_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v9_numeric, Nine.Rows.v9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v10_numeric, Nine.Rows.v10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v75_numeric, Nine.Rows.v75_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v76_numeric, Nine.Rows.v76_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v77_numeric, Nine.Rows.v77_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v12_numeric, Nine.Rows.v12_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v78_numeric, Nine.Rows.v78_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v79_numeric, Nine.Rows.v79_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v80_numeric, Nine.Rows.v80_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v57_numeric, Nine.Rows.v57_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v81_numeric, Nine.Rows.v81_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v82_numeric, Nine.Rows.v82_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v83_numeric, Nine.Rows.v83_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v84_numeric, Nine.Rows.v84_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v55_numeric, Nine.Rows.v55_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v85_numeric, Nine.Rows.v85_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v60_numeric, Nine.Rows.v60_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v86_numeric, Nine.Rows.v86_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v87_numeric, Nine.Rows.v87_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v62_numeric, Nine.Rows.v62_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v88_numeric, Nine.Rows.v88_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v89_numeric, Nine.Rows.v89_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v90_numeric, Nine.Rows.v90_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v91_numeric, Nine.Rows.v91_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v92_numeric, Nine.Rows.v92_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v93_numeric, Nine.Rows.v93_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v94_numeric, Nine.Rows.v94_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v95_numeric, Nine.Rows.v95_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v96_numeric, Nine.Rows.v96_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v97_numeric, Nine.Rows.v97_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v98_numeric, Nine.Rows.v98_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v99_numeric, Nine.Rows.v99_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v100_numeric, Nine.Rows.v100_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v71_numeric, Nine.Rows.v71_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v101_numeric, Nine.Rows.v101_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v102_numeric, Nine.Rows.v102_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v103_numeric, Nine.Rows.v103_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v104_numeric, Nine.Rows.v104_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v105_numeric, Nine.Rows.v105_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v106_numeric, Nine.Rows.v106_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v107_numeric, Nine.Rows.v107_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v41_numeric, Nine.Rows.v41_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.v108_numeric, Nine.Rows.v108_common⟩,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def tree1302 : Branch.Tree :=
  (.edge 43
   (.edge 243
    (.edge 37 (.edge 100 .leaf (.edge 49 .leaf .leaf))
     (.edge 45
      (.edge 204
       (.edge 57 .leaf
        (.edge 27 (.edge 18 (.edge 42 (.combine 2 1 [(22,12),(42,13),(126,14)]) .leaf) .leaf) (.edge 211 (.edge 42 .leaf .leaf) .leaf))) (.edge 11 .leaf .leaf))
      (.edge 39
       (.edge 57 .leaf
        (.edge 10
         (.edge 28 (.edge 18 (.combine 2 1 [(21,12),(43,15),(126,16)]) .leaf) (.edge 18 (.combine 2 1 [(43,17),(126,18)]) .leaf))
         (.edge 18 (.cut 11 ⟨666703,574751,825792,399938⟩ .leaf .leaf .leaf .leaf) (.cut 27 ⟨674100,566468,812919,501676⟩ .leaf .leaf .leaf .leaf))))
       (.edge 8 (.edge 57 .leaf .leaf)
        (.edge 133
         (.edge 202
          (.edge 242
           (.edge 44
            (.cut 4 ⟨698664,724654,0,0⟩ .leaf
             (.cut 4 ⟨703377,719941,0,0⟩ .leaf
              (.cut 4 ⟨705734,717584,0,0⟩ (.combine 2 1 [(148,52),(126,53)])
               (.cut 4 ⟨706912,716406,0,0⟩ (.cut 53 ⟨705732,716632,0,0⟩ .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf) .leaf .leaf) .leaf) (.cut 30 ⟨708001,524015,748011,429703⟩ .leaf .leaf .leaf .leaf)) .leaf) .leaf)))))
    (.edge 248
     (.edge 100 (.edge 21 .leaf (.edge 102 .leaf .leaf))
      (.edge 49 (.edge 3 (.edge 131 .leaf .leaf) .leaf)
       (.edge 48 (.edge 3 (.edge 15 (.edge 151 .leaf .leaf) .leaf) (.edge 151 .leaf .leaf)) .leaf)))
     (.edge 51 (.edge 21 (.edge 40 .leaf .leaf) (.edge 13 .leaf .leaf)) (.edge 52 (.edge 13 .leaf .leaf) .leaf))))
   (.edge 170
    (.edge 37
     (.edge 100 .leaf (.edge 49 .leaf (.edge 151 (.combine 2 1 [(148,7),(126,4)]) .leaf)))
     (.edge 250
      (.edge 204
       (.edge 57 .leaf
        (.edge 18 (.edge 27 (.edge 42 (.combine 2 1 [(22,12),(42,13),(126,14)]) .leaf) .leaf) .leaf)) (.edge 59 (.edge 11 .leaf .leaf) .leaf))
      (.edge 39
       (.edge 57 .leaf
        (.edge 18
         (.edge 10
          (.edge 28 (.edge 45 .leaf (.combine 2 1 [(21,12),(43,15),(126,16)])) (.combine 2 1 [(43,17),(126,18)])) (.cut 11 ⟨666703,574751,825792,399938⟩ .leaf .leaf .leaf .leaf)) (.edge 60 (.cut 27 ⟨674100,566468,812919,501676⟩ .leaf .leaf .leaf .leaf) .leaf)))
       (.edge 57 (.edge 202 (.cut 30 ⟨719006,524015,737006,429703⟩ .leaf .leaf .leaf .leaf) .leaf) (.edge 8 .leaf .leaf)))))
    (.edge 180
     (.edge 250
      (.edge 211
       (.edge 204 (.edge 27 (.edge 42 (.combine 2 1 [(22,8),(126,9)]) .leaf) .leaf) (.edge 11 .leaf .leaf))
       (.edge 60
        (.edge 18 (.edge 27 (.edge 42 (.combine 2 1 [(21,8),(43,13),(126,14)]) .leaf) .leaf) .leaf) .leaf))
      (.edge 60
       (.edge 39
        (.edge 10
         (.edge 28 (.edge 18 (.edge 45 .leaf (.combine 2 1 [(21,29),(43,15),(126,16)])) .leaf) .leaf)
         (.edge 18 (.cut 11 ⟨666703,574751,825792,399938⟩ .leaf .leaf .leaf .leaf) (.combine 2 1 [(43,10),(126,11)]))) (.edge 8 .leaf .leaf))
       (.edge 208 (.edge 8 (.edge 39 .leaf .leaf) .leaf)
        (.edge 66 .leaf (.edge 8 .leaf (.edge 19 .leaf (.edge 31 .leaf (.combine 2 1 [(22,3),(126,30)]))))))))
     (.edge 164
      (.edge 62
       (.edge 83
        (.edge 66 .leaf
         (.edge 19
          (.edge 20
           (.edge 161 .leaf (.edge 63 (.combine 2 1 [(43,32),(126,30)]) (.combine 2 1 [(43,33),(126,30)])))
           (.edge 161 (.combine 2 1 [(43,31),(126,27)]) (.edge 63 (.combine 2 1 [(43,32),(126,30)]) (.combine 2 1 [(43,33),(126,30)]))))
          (.edge 161
           (.edge 31 (.cut 30 ⟨734872,524015,721140,429703⟩ .leaf .leaf .leaf .leaf) (.cut 30 ⟨735534,524015,720478,429703⟩ .leaf .leaf .leaf .leaf)) (.edge 63 (.combine 2 1 [(43,32),(126,30)]) (.combine 2 1 [(43,33),(126,30)])))))
        (.edge 66 .leaf
         (.edge 95
          (.edge 231 (.edge 230 (.combine 2 1 [(43,34),(126,30)]) (.combine 2 1 [(43,35),(126,20)])) (.combine 2 1 [(43,19),(126,20)]))
          (.edge 121
           (.edge 97
            (.edge 108 (.edge 94 (.combine 2 1 [(43,50),(126,20)]) (.combine 2 1 [(43,51),(126,20)])) (.combine 2 1 [(43,31),(126,20)])) (.combine 2 1 [(43,36),(126,20)])) (.combine 2 1 [(43,21),(126,20)])))))
       (.edge 67
        (.edge 66 .leaf
         (.edge 111 (.edge 237 (.combine 2 1 [(43,22),(126,20)]) (.combine 2 1 [(43,23),(126,20)]))
          (.edge 233
           (.edge 123 (.combine 2 1 [(22,37),(21,38),(126,20)]) (.combine 2 1 [(43,39),(126,20)]))
           (.edge 110 (.combine 2 1 [(43,39),(126,20)])
            (.edge 143 (.combine 2 1 [(22,45),(21,40),(126,20)]) (.combine 2 1 [(22,46),(21,47),(126,20)]))))))
        (.edge 77
         (.edge 167
          (.edge 110
           (.edge 111 (.edge 237 (.combine 2 1 [(43,22),(126,20)]) (.combine 2 1 [(43,23),(126,20)])) (.combine 2 1 [(43,39),(126,20)])) (.edge 143 (.combine 2 1 [(43,40),(126,20)]) (.combine 2 1 [(43,41),(126,25)]))) (.edge 113 (.combine 2 1 [(43,24),(126,25)]) (.combine 2 1 [(43,26),(126,27)])))
         (.edge 29 (.edge 30 (.combine 2 1 [(126,27)]) (.combine 2 1 [(126,27)]))
          (.edge 17
           (.edge 0 (.combine 2 1 [(43,42),(126,27)]) (.edge 61 (.combine 2 1 [(43,42),(126,27)]) (.combine 2 1 [(43,48),(126,27)])))
           (.edge 61 (.combine 2 1 [(43,42),(126,27)]) (.edge 2 (.combine 2 1 [(43,49),(126,27)]) (.combine 2 1 [(43,49),(126,27)]))))))))
      (.edge 1
       (.edge 67 .leaf
        (.edge 6
         (.edge 2
          (.edge 29 (.edge 30 (.combine 2 1 [(126,27)]) (.combine 2 1 [(126,27)]))
           (.edge 0 (.combine 2 1 [(126,27)]) (.edge 17 (.combine 2 1 [(126,27)]) (.combine 2 1 [(126,27)]))))
          (.edge 65 (.combine 2 1 [(43,28),(126,27)]) (.edge 5 (.combine 2 1 [(43,43),(126,44)]) (.combine 2 1 [(43,43),(126,44)]))))
         (.edge 4
          (.edge 65 (.combine 2 1 [(43,28),(126,27)]) (.edge 5 (.combine 2 1 [(43,43),(126,44)]) (.combine 2 1 [(43,43),(126,44)]))) .leaf))) .leaf)))))

private theorem checked1302 :
    Branch.checkWith profiles rows1302 ⟨1,3,0,2⟩ edgesUsed [] tree1302 = true := by
  decide +kernel

def remaining15 : List Quad := [
  ⟨0,1,3,2⟩, ⟨0,2,3,1⟩, ⟨0,3,1,2⟩, ⟨0,3,2,1⟩, ⟨1,0,2,3⟩,
  ⟨1,2,0,3⟩, ⟨1,3,2,0⟩, ⟨2,0,1,3⟩, ⟨2,0,3,1⟩, ⟨2,1,3,0⟩,
  ⟨2,3,1,0⟩, ⟨3,0,2,1⟩, ⟨3,1,0,2⟩, ⟨3,1,2,0⟩, ⟨3,2,0,1⟩]

theorem remaining15_length : remaining15.length = 15 := by decide +kernel

theorem remaining15_nodup : remaining15.Nodup := by decide +kernel

theorem remaining15_subset {q : Quad} (hq : q ∈ remaining15) : q ∈ remaining20 := by
  have h : ∀ p ∈ remaining15, p ∈ remaining20 := by decide +kernel
  exact h q hq

/-- All four peaks are among the first four positions, in some order. -/
theorem remaining15_perm {q : Quad} (hq : q ∈ remaining15) :
    q.a < 4 ∧ q.b < 4 ∧ q.c < 4 ∧ q.d < 4 ∧ [q.a,q.b,q.c,q.d].Nodup ∧
      (∀ k ∈ [0,1,2,3], k ∈ [q.a,q.b,q.c,q.d]) := by
  have h : ∀ p ∈ remaining15, p.a < 4 ∧ p.b < 4 ∧ p.c < 4 ∧ p.d < 4 ∧
      [p.a,p.b,p.c,p.d].Nodup ∧ (∀ k ∈ [0,1,2,3], k ∈ [p.a,p.b,p.c,p.d]) := by decide +kernel
  exact h q hq

theorem mem_remaining15 {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 9 ≤ q ∧ q ∣ Nat.gcd (n.choose 9) (n.choose j))
    (hr : NineRestrictions n) : Quad.pack pos ∈ remaining15 := by
  have hn14 : 14 ≤ n := by omega
  have hn9 : 9 ≤ n := le_trans (by decide) hn14
  have hfs : ∀ f ∈ profiles, f.bound n pos :=
    List.forall_mem_cons.mpr ⟨P54.bound hij hj ht hd hbad,
      List.forall_mem_cons.mpr ⟨P99.bound hij hj ht hd hbad,
        List.forall_mem_cons.mpr ⟨P164.bound hij hj ht hd hbad, by simp⟩⟩⟩
  have he : Holds n edgesUsed :=
    holds_append (MoreEdges.verified hr.1 hn14) (Multi.baseEdges_hold hr.1 hn14)
  have hc : ∀ p ∈ remaining20,
      p ≠ ⟨2,0,4,1⟩ → p ≠ ⟨4,0,2,1⟩ → p ≠ ⟨3,2,1,0⟩ → p ≠ ⟨0,2,1,3⟩ → p ≠ ⟨1,3,0,2⟩ →
      p ∈ remaining15 := by decide +kernel
  have ha2041 : Combine.RowsHold (levels n) aux2041 :=
    Combine.RowsHold.cons (Gain.cut0_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut2_holds hr.1 hn9) <|
    Combine.RowsHold.nil _
  have ha4021 : Combine.RowsHold (levels n) aux4021 :=
    Combine.RowsHold.cons (Gain.cut0_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut1_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut2_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut3_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut4_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut5_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut6_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut7_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut8_holds hr.1 hn9) <|
    Combine.RowsHold.cons (Gain.cut9_holds hr.1 hn9) <|
    Combine.RowsHold.nil _
  exact hc _ (mem_remaining20 hij hj ht hd hbad hr)
    (Branch.excludeWith hn14 ht hd hr hfs valid2041 he ha2041 checked2041)
    (Branch.excludeWith hn14 ht hd hr hfs valid4021 he ha4021 checked4021)
    (Branch.excludeWith hn14 ht hd hr hfs valid3210 he (Combine.RowsHold.nil _) checked3210)
    (Branch.excludeWith hn14 ht hd hr hfs valid0213 he (Combine.RowsHold.nil _) checked0213)
    (Branch.excludeWith hn14 ht hd hr hfs valid1302 he (Combine.RowsHold.nil _) checked1302)

end Erdos699.Peaks.Nine.Portfolio
