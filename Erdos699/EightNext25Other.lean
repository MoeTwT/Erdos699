module

public import Erdos699.EightHkPolePrices
public import Erdos699.EightNext25Tree

/-!
# The remaining 130 three-pole corners for 0413
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0413
open Nine Nine.Combine Hk

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

structure OtherPrices (x : Quad) : Prop where
  h23_0 : 397250000000 ≤ pairPrice 6944 5352 0 346 16397 x.a x.b x.d
  h27_1 : 500130000000 ≤ pairPrice 6313 0 5893 545 15188 x.a x.b x.d
  h27_3 : 438650000000 ≤ pairPrice 6172 0 5949 347 15712 x.a x.b x.d
  h23_4 : 316270000000 ≤ pairPrice 6830 5432 0 267 16627 x.a x.b x.d
  h27_5 : 437130000000 ≤ pairPrice 6235 0 5920 455 15481 x.a x.b x.d

theorem pair_valid {x : Quad} (hold : PolePrices x) (h : OtherPrices x) :
    ProductTree.Valid pairRows x := by
  unfold ProductTree.Valid pairRows
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨Hk.cut23 (a:=666231) (b:=746800) (by decide) hold.h23b (by decide +kernel),
    Hk.cut23 (a:=770292) (b:=706008) (by decide) hold.h23e (by decide +kernel),
    Hk.cut23 (a:=775387) (b:=702323) (by decide) hold.h23e (by decide +kernel),
    Hk.cut23 (a:=785969) (b:=695997) (by decide) hold.h23e (by decide +kernel),
    Hk.cut27 (a:=785969) (d:=674271) (by decide) h.h27_3 (by decide +kernel),
    Hk.cut23 (a:=790392) (b:=693819) (by decide) hold.h23e (by decide +kernel),
    Hk.cut27 (a:=790392) (d:=672401) (by decide) h.h27_3 (by decide +kernel),
    Hk.cut23 (a:=792314) (b:=692951) (by decide) hold.h23e (by decide +kernel),
    Hk.cut27 (a:=792314) (d:=671692) (by decide) h.h27_3 (by decide +kernel),
    Hk.cut23 (a:=800476) (b:=689760) (by decide) hold.h23e (by decide +kernel),
    Hk.cut27 (a:=800476) (d:=669335) (by decide) h.h27_3 (by decide +kernel),
    Hk.cut23 (a:=803761) (b:=688691) (by decide) hold.h23e (by decide +kernel),
    Hk.cut27 (a:=803761) (d:=668667) (by decide) h.h27_3 (by decide +kernel),
    Hk.cut23 (a:=806029) (b:=688022) (by decide) hold.h23e (by decide +kernel),
    Hk.cut27 (a:=806029) (d:=668295) (by decide) h.h27_3 (by decide +kernel),
    Hk.cut23 (a:=808195) (b:=687434) (by decide) hold.h23e (by decide +kernel),
    Hk.cut27 (a:=808195) (d:=668008) (by decide) h.h27_3 (by decide +kernel),
    Hk.cut27 (a:=809690) (d:=667847) (by decide) h.h27_3 (by decide +kernel),
    Hk.cut27 (a:=810466) (d:=667776) (by decide) h.h27_3 (by decide +kernel),
    Hk.cut23 (a:=813246) (b:=686255) (by decide) hold.h23e (by decide +kernel),
    Hk.cut27 (a:=813246) (d:=667254) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=814985) (b:=685261) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=814985) (d:=666760) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=815669) (b:=684410) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=815669) (d:=666577) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=816125) (b:=683862) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=816125) (d:=666458) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=816420) (b:=683516) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=816420) (d:=666383) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=816606) (b:=683301) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=816606) (d:=666336) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=816722) (b:=683168) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=816722) (d:=666307) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=816793) (b:=683087) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=816793) (d:=666289) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=816837) (b:=683037) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=816837) (d:=666278) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=816864) (b:=683006) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=816864) (d:=666271) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=816881) (b:=682987) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=816881) (d:=666267) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=816891) (b:=682976) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=816891) (d:=666265) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=816897) (b:=682969) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=816897) (d:=666263) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=816901) (b:=682964) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=816901) (d:=666262) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=816903) (b:=682962) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut23 (a:=816904) (b:=682961) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=816904) (d:=666261) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=816905) (b:=682960) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut23 (a:=818825) (b:=680907) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=818825) (d:=665809) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=820704) (b:=679100) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=820704) (d:=665412) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=821678) (b:=678233) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=821678) (d:=665224) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=822458) (b:=677570) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=822458) (d:=665081) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=823376) (b:=676823) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=823376) (d:=664923) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=824389) (b:=676040) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=824389) (d:=664760) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=827104) (b:=674131) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=827104) (d:=664385) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=828668) (b:=673147) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=828668) (d:=664208) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=829369) (b:=672732) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=829369) (d:=664139) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=830262) (b:=672225) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=830262) (d:=664059) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=831313) (b:=671658) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=831313) (d:=663976) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=832440) (b:=671086) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=832440) (d:=663902) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=833528) (b:=670568) (by decide) h.h23_4 (by decide +kernel),
    Hk.cut27 (a:=833528) (d:=663845) (by decide) h.h27_5 (by decide +kernel),
    Hk.cut23 (a:=834475) (b:=669823) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=834475) (d:=663572) (by decide) h.h27_1 (by decide +kernel),
    Hk.cut23 (a:=835482) (b:=668808) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=835482) (d:=663270) (by decide) h.h27_1 (by decide +kernel),
    Hk.cut23 (a:=836599) (b:=667732) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=836599) (d:=662948) (by decide) h.h27_1 (by decide +kernel),
    Hk.cut23 (a:=837749) (b:=666675) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=837749) (d:=662631) (by decide) h.h27_1 (by decide +kernel),
    Hk.cut23 (a:=838841) (b:=665717) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=838841) (d:=662343) (by decide) h.h27_1 (by decide +kernel),
    Hk.cut23 (a:=839795) (b:=664914) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=839795) (d:=662103) (by decide) h.h27_1 (by decide +kernel),
    Hk.cut23 (a:=840567) (b:=664287) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=840567) (d:=661915) (by decide) h.h27_1 (by decide +kernel),
    Hk.cut23 (a:=841546) (b:=663518) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=841546) (d:=661686) (by decide) h.h27_1 (by decide +kernel),
    Hk.cut23 (a:=842723) (b:=662634) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=842723) (d:=661425) (by decide) h.h27_1 (by decide +kernel),
    Hk.cut23 (a:=844033) (b:=661696) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=844033) (d:=661151) (by decide) h.h27_1 (by decide +kernel),
    Hk.cut23 (a:=845370) (b:=660789) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=845370) (d:=660889) (by decide) h.h27_1 (by decide +kernel),
    Hk.cut23 (a:=846613) (b:=659988) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=846613) (d:=660663) (by decide) h.h27_1 (by decide +kernel),
    Hk.cut23 (a:=847666) (b:=659340) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=847666) (d:=660483) (by decide) h.h27_1 (by decide +kernel),
    Hk.cut23 (a:=848487) (b:=658854) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=848487) (d:=660351) (by decide) h.h27_1 (by decide +kernel),
    Hk.cut23 (a:=849083) (b:=658511) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=849083) (d:=660260) (by decide) h.h27_1 (by decide +kernel),
    Hk.cut23 (a:=849493) (b:=658280) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=849493) (d:=660199) (by decide) h.h27_1 (by decide +kernel),
    Hk.cut23 (a:=849763) (b:=658130) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=849763) (d:=660160) (by decide) h.h27_1 (by decide +kernel),
    Hk.cut23 (a:=849936) (b:=658035) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=849936) (d:=660135) (by decide) h.h27_1 (by decide +kernel),
    Hk.cut23 (a:=850046) (b:=657975) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=850046) (d:=660120) (by decide) h.h27_1 (by decide +kernel),
    Hk.cut23 (a:=850193) (b:=657895) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=850193) (d:=660099) (by decide) h.h27_1 (by decide +kernel),
    Hk.cut23 (a:=850549) (b:=657703) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=850549) (d:=660050) (by decide) h.h27_1 (by decide +kernel),
    Hk.cut23 (a:=851355) (b:=657280) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=851355) (d:=659944) (by decide) h.h27_1 (by decide +kernel),
    Hk.cut23 (a:=852954) (b:=656482) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=852954) (d:=659752) (by decide) h.h27_1 (by decide +kernel),
    Hk.cut23 (a:=855523) (b:=655313) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=855523) (d:=659498) (by decide) h.h27_1 (by decide +kernel),
    Hk.cut23 (a:=858650) (b:=654068) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=858650) (d:=659276) (by decide) h.h27_1 (by decide +kernel),
    Hk.cut23 (a:=861419) (b:=653121) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut23 (a:=863191) (b:=652587) (by decide) h.h23_0 (by decide +kernel),
    Hk.cut27 (a:=863191) (d:=659125) (by decide) h.h27_1 (by decide +kernel), fun _ => trivial⟩

theorem valid_given {x : Quad} (hl : ProductTree.Valid legacyRows x)
    (hold : PolePrices x) (h : OtherPrices x) (h25 : Next25.Rounded.Prices x) :
    ProductTree.Valid table x := by
  intro r hr
  rcases List.mem_append.mp hr with hm | hm
  · exact (List.mem_append.mp hm).elim (hl r) (pair_valid hold h r)
  exact Next25.Rounded.valid h25 r hm

end Erdos699.Peaks.Eight.Ord0413
