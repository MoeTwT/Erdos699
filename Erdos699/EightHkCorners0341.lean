module

public import Erdos699.EightHkTree0341
public import Erdos699.EightHkPolePrices

/-!
# Three-pole bounds for the order 0341

The 113 corner tests are strict comparisons of natural numbers.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341
open Nine Nine.Combine Hk FourPoint

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 1000000000

theorem last_bounds {x : Quad} (h : PolePrices x) :
    ProductTree.Valid (table.drop 96) x := by
  unfold ProductTree.Valid table
  simp only [List.drop_succ_cons, List.drop_zero, List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨Hk.cut27 (a:=710714) (d:=822250) (by decide) h.h27b (by decide +kernel),
    Hk.cut27 (a:=701323) (d:=839000) (by decide) h.h27c (by decide +kernel),
    Hk.cut23 (a:=877120) (b:=653800) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=875548) (b:=653900) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=873386) (b:=654100) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=872524) (b:=654200) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=871037) (b:=654400) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=869758) (b:=654600) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=867584) (b:=655000) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=867098) (b:=655100) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=863354) (b:=656000) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=862990) (b:=656100) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=862634) (b:=656200) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=858849) (b:=657400) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=858566) (b:=657500) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=858287) (b:=657600) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=855689) (b:=658600) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=855446) (b:=658700) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=853818) (b:=659400) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=852723) (b:=659900) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=852511) (b:=660000) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=851274) (b:=660600) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=850679) (b:=660900) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=850484) (b:=661000) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=849531) (b:=661500) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=848615) (b:=662000) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=847387) (b:=662700) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=844479) (b:=664500) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=844327) (b:=664600) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=841322) (b:=666700) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=841188) (b:=666800) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=838032) (b:=669300) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=835332) (b:=671700) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=835225) (b:=671800) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=832611) (b:=674400) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=832516) (b:=674500) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=830346) (b:=676900) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=828687) (b:=678900) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=828608) (b:=679000) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=826712) (b:=681500) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=825727) (b:=682900) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=825659) (b:=683000) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=824923) (b:=684100) (by decide) h.h23f (by decide +kernel),
    Hk.cut23 (a:=824029) (b:=684600) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=823076) (b:=684700) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=822198) (b:=684800) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=821380) (b:=684900) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=820611) (b:=685000) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=819883) (b:=685100) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=819190) (b:=685200) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=818528) (b:=685300) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=817893) (b:=685400) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=817282) (b:=685500) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=816693) (b:=685600) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=816123) (b:=685700) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=815035) (b:=685900) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=813030) (b:=686300) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=811646) (b:=686600) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=809517) (b:=687100) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=808327) (b:=687400) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=807943) (b:=687500) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=807564) (b:=687600) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=807192) (b:=687700) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=806825) (b:=687800) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=806463) (b:=687900) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=798122) (b:=690600) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=797853) (b:=690700) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=797322) (b:=690900) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=789578) (b:=694200) (by decide) h.h23e (by decide +kernel),
    Hk.cut23 (a:=666255) (b:=746600) (by decide) h.h23b (by decide +kernel),
    Hk.cut27 (a:=862617) (d:=660400) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=860042) (d:=660500) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=858356) (d:=660600) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=852190) (d:=661200) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=851428) (d:=661300) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=848729) (d:=661700) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=848122) (d:=661800) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=847536) (d:=661900) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=840391) (d:=663400) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=839990) (d:=663500) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=835618) (d:=664700) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=835285) (d:=664800) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=833990) (d:=665200) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=833675) (d:=665300) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=830421) (d:=666400) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=830142) (d:=666500) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=827736) (d:=667400) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=827480) (d:=667500) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=826722) (d:=667800) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=824782) (d:=668600) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=824547) (d:=668700) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=824314) (d:=668800) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=824083) (d:=668900) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=823853) (d:=669000) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=823624) (d:=669100) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=823171) (d:=669300) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=822947) (d:=669400) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=822724) (d:=669500) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=822065) (d:=669800) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=820781) (d:=670400) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=820571) (d:=670500) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=819137) (d:=671200) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=818343) (d:=671600) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=818147) (d:=671700) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=817182) (d:=672200) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=816427) (d:=672600) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=816241) (d:=672700) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=815324) (d:=673200) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=815143) (d:=673300) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=813208) (d:=674400) (by decide) h.h27d (by decide +kernel),
    Hk.cut27 (a:=712744) (d:=810700) (by decide) h.h27b (by decide +kernel),
    Hk.cut27 (a:=712721) (d:=810800) (by decide) h.h27b (by decide +kernel),
    Hk.cut27 (a:=702087) (d:=838100) (by decide) h.h27c (by decide +kernel), fun _ => trivial⟩

end Erdos699.Peaks.Eight.Ord0341
