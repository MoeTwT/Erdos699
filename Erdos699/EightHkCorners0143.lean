module

public import Erdos699.EightHkTree0143
public import Erdos699.EightHkPolePrices

/-!
# Three-pole bounds for the order 0143

The 69 corner tests are strict comparisons of natural numbers.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143
open Nine Nine.Combine Hk FourPoint

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 1000000000

theorem last_bounds {x : Quad} (h : PolePrices x) :
    ProductTree.Valid (table.drop 86) x := by
  unfold ProductTree.Valid table
  simp only [List.drop_succ_cons, List.drop_zero, List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨Hk.cut23 (a:=877120) (b:=653800) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=875548) (b:=653900) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=871037) (b:=654400) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=869758) (b:=654600) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=866176) (b:=655300) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=865738) (b:=655400) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=862634) (b:=656200) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=858287) (b:=657600) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=858011) (b:=657700) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=854968) (b:=658900) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=854733) (b:=659000) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=853818) (b:=659400) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=849531) (b:=661500) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=849345) (b:=661600) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=848977) (b:=661800) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=842426) (b:=665900) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=842006) (b:=666200) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=841868) (b:=666300) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=839248) (b:=668300) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=839124) (b:=668400) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=837445) (b:=669800) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=835654) (b:=671400) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=835546) (b:=671500) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=832899) (b:=674100) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=832802) (b:=674200) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=830089) (b:=677200) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=830004) (b:=677300) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=828292) (b:=679400) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=828214) (b:=679500) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=827676) (b:=680200) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=826785) (b:=681400) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=826712) (b:=681500) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=825187) (b:=683700) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=825120) (b:=683800) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=824988) (b:=684000) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=824029) (b:=684600) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=823076) (b:=684700) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=822198) (b:=684800) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=821380) (b:=684900) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=817893) (b:=685400) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=817282) (b:=685500) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=814007) (b:=686100) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=813513) (b:=686200) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=811646) (b:=686600) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=810770) (b:=686800) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=810344) (b:=686900) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=808717) (b:=687300) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=808327) (b:=687400) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=798666) (b:=690400) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=798393) (b:=690500) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=782833) (b:=697700) (by decide) h.h23e (by decide +kernel),
    Hk.cut27 (a:=857004) (d:=660700) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=842512) (d:=662900) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=832450) (d:=665700) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=827736) (d:=667400) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=827480) (d:=667500) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=824314) (d:=668800) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=824083) (d:=668900) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=823853) (d:=669000) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=823624) (d:=669100) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=823397) (d:=669200) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=822947) (d:=669400) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=822724) (d:=669500) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=822503) (d:=669600) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=821632) (d:=670000) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=820571) (d:=670500) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=818343) (d:=671600) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=814075) (d:=673900) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=708262) (d:=832400) (by decide) h.h27c (by decide +kernel), fun _ => trivial⟩

end Erdos699.Peaks.Eight.Ord0143
