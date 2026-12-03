import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-10225422953944712),(-13598483966856393,-10878787173485114),(-15420626324859657,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (768,15025,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-10344232956146327),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (768,15025,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-11636559243906772,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (768,15037,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03L : Box := [(56593902016227524,57772941641565597),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03RL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03RLL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-8072702332061615),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit

def boxR03RLR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8072702332061615,-7534522176590841),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03RLRL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8072702332061615,-7534522176590841),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03RLRL : EfficientHigh.check ruleR03RLRL boxR03RLRL = true := by decide +kernel

theorem areaR03RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRL boxR03RLRL).symm.trans geometryR03RLRL) hit

def boxR03RLRR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8072702332061615,-7534522176590841),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03RLRRL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8072702332061615,-7534522176590841),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR03RLRRL : EfficientHigh.check ruleR03RLRRL boxR03RLRRL = true := by decide +kernel

theorem areaR03RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRRL boxR03RLRRL).symm.trans geometryR03RLRRL) hit

def boxR03RLRRR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8072702332061615,-7534522176590841),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR03RLRRR : EfficientHigh.check ruleR03RLRRR boxR03RLRRR = true := by decide +kernel

theorem areaR03RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRRR boxR03RLRRR).symm.trans geometryR03RLRRR) hit

theorem areaR03RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLRR 6 hit with left | right
  · exact areaR03RLRRL p w left
  · exact areaR03RLRRR p w right

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLR 3 hit with left | right
  · exact areaR03RLRL p w left
  · exact areaR03RLRR p w right

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 4 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 4 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (768,15048,8,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-5438941785627938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04L : Box := [(56593902016227524,57772941641565597),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-5438941785627938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-5438941785627938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04RL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-21757574346970227,-16318180760227671),(-8610882487532389,-5438941785627938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04RLL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8072702332061615),(-21757574346970227,-16318180760227671),(-8610882487532389,-5438941785627938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit

def boxR04RLR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8072702332061615,-7534522176590841),(-21757574346970227,-16318180760227671),(-8610882487532389,-5438941785627938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 5]⟩,(.cut 4 7 true (.side 8 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 4 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-7534522176590841,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-5438941785627938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04RRL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-7534522176590841,-6996342021120067),(-21757574346970227,-16318180760227671),(-8610882487532389,-5438941785627938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04RRLL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-7534522176590841,-6996342021120067),(-21757574346970227,-19037877553598949),(-8610882487532389,-5438941785627938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLL : EfficientHigh.check ruleR04RRLL boxR04RRLL = true := by decide +kernel

theorem areaR04RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLL boxR04RRLL).symm.trans geometryR04RRLL) hit

def boxR04RRLR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-7534522176590841,-6996342021120067),(-19037877553598949,-16318180760227671),(-8610882487532389,-5438941785627938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRLR : EfficientHigh.check ruleR04RRLR boxR04RRLR = true := by decide +kernel

theorem areaR04RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLR boxR04RRLR).symm.trans geometryR04RRLR) hit

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRL 5 hit with left | right
  · exact areaR04RRLL p w left
  · exact areaR04RRLR p w right

def boxR04RRR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6996342021120067,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-5438941785627938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04RRRL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6996342021120067,-6458161865649292),(-21757574346970227,-19037877553598949),(-8610882487532389,-5438941785627938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RRRL : EfficientHigh.check ruleR04RRRL boxR04RRRL = true := by decide +kernel

theorem areaR04RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRL boxR04RRRL).symm.trans geometryR04RRRL) hit

def boxR04RRRR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-5438941785627938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04RRRRL : Box := [(57772941641565597,58362461454234633),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-5438941785627938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RRRRL : EfficientHigh.check ruleR04RRRRL boxR04RRRRL = true := by decide +kernel

theorem areaR04RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRL boxR04RRRRL).symm.trans geometryR04RRRRL) hit

def boxR04RRRRR : Box := [(58362461454234633,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-5438941785627938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04RRRRRL : Box := [(58362461454234633,58951981266903670),(353711887601422013,357249006477436233),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-5438941785627938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04RRRRRLL : Box := [(58362461454234633,58951981266903670),(353711887601422013,357249006477436233),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-5438941785627938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04RRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRRRLL : EfficientHigh.check ruleR04RRRRRLL boxR04RRRRRLL = true := by decide +kernel

theorem areaR04RRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRRLL boxR04RRRRRLL).symm.trans geometryR04RRRRRLL) hit

def boxR04RRRRRLR : Box := [(58362461454234633,58951981266903670),(353711887601422013,357249006477436233),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-5438941785627938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04RRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRRRLR : EfficientHigh.check ruleR04RRRRRLR boxR04RRRRRLR = true := by decide +kernel

theorem areaR04RRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRRLR boxR04RRRRRLR).symm.trans geometryR04RRRRRLR) hit

theorem areaR04RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRRRL 2 hit with left | right
  · exact areaR04RRRRRLL p w left
  · exact areaR04RRRRRLR p w right

def boxR04RRRRRR : Box := [(58362461454234633,58951981266903670),(357249006477436233,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-5438941785627938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04RRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR04RRRRRR : EfficientHigh.check ruleR04RRRRRR boxR04RRRRRR = true := by decide +kernel

theorem areaR04RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRRR boxR04RRRRRR).symm.trans geometryR04RRRRRR) hit

theorem areaR04RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRRR 1 hit with left | right
  · exact areaR04RRRRRL p w left
  · exact areaR04RRRRRR p w right

theorem areaR04RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRR 0 hit with left | right
  · exact areaR04RRRRL p w left
  · exact areaR04RRRRR p w right

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRR 5 hit with left | right
  · exact areaR04RRRL p w left
  · exact areaR04RRRR p w right

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 4 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 4 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (768,15048,15,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-5107939462807193),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05L : Box := [(56593902016227524,57772941641565597),(353711887601422013,360786125353450453),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-5107939462807193),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-5107939462807193),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05RL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-16318180760227671,-10878787173485114),(-8610882487532389,-5107939462807193),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-5107939462807193),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05RRL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-7534522176590841,-6996342021120067),(-16318180760227671,-10878787173485114),(-8610882487532389,-5107939462807193),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (1,0) .done (.branch (2,0) .done (.branch (1,3) .done .done))) .done)

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit

def boxR05RRR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6996342021120067,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-5107939462807193),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05RRRL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6996342021120067,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-5107939462807193),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RRRL : EfficientHigh.check ruleR05RRRL boxR05RRRL = true := by decide +kernel

theorem areaR05RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRL boxR05RRRL).symm.trans geometryR05RRRL) hit

def boxR05RRRR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6996342021120067,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-5107939462807193),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05RRRRL : Box := [(57772941641565597,58362461454234633),(353711887601422013,360786125353450453),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6996342021120067,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-5107939462807193),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RRRRL : EfficientHigh.check ruleR05RRRRL boxR05RRRRL = true := by decide +kernel

theorem areaR05RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRL boxR05RRRRL).symm.trans geometryR05RRRRL) hit

def boxR05RRRRR : Box := [(58362461454234633,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6996342021120067,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-5107939462807193),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05RRRRRL : Box := [(58362461454234633,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6996342021120067,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-6859410975169791),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05RRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05RRRRRL : EfficientHigh.check ruleR05RRRRRL boxR05RRRRRL = true := by decide +kernel

theorem areaR05RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRRL boxR05RRRRRL).symm.trans geometryR05RRRRRL) hit

def boxR05RRRRRR : Box := [(58362461454234633,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6996342021120067,-6458161865649292),(-13598483966856393,-10878787173485114),(-6859410975169791,-5107939462807193),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05RRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RRRRRR : EfficientHigh.check ruleR05RRRRRR boxR05RRRRRR = true := by decide +kernel

theorem areaR05RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRRR boxR05RRRRRR).symm.trans geometryR05RRRRRR) hit

theorem areaR05RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRRRR 6 hit with left | right
  · exact areaR05RRRRRL p w left
  · exact areaR05RRRRRR p w right

theorem areaR05RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRRR 0 hit with left | right
  · exact areaR05RRRRL p w left
  · exact areaR05RRRRR p w right

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRR 5 hit with left | right
  · exact areaR05RRRL p w left
  · exact areaR05RRRR p w right

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 4 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 4 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (768,15048,18,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-5267405800716889),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (768,15090,8,0) = some boxR06 := by native_decide

def boxR07 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-12916323731298583,-9467086672561736),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (768,15098,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-12916323731298583,-9780955140672142),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (768,15098,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6996342021120067,-6458161865649292),(-13598483966856393,-10878787173485114),(-12685583785974092,-10459200847433841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (768,15111,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-19037877553598949,-16318180760227671),(-10795292598121486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (768,15122,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-19037877553598949,-16318180760227671),(-11157485771097488,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (768,15122,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5244727114145332),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR12L : Box := [(56593902016227524,57772941641565597),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5244727114145332),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5244727114145332),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR12RL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-5381801554707744),(-21757574346970227,-16318180760227671),(-8610882487532389,-5244727114145332),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR12RLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-5919981710178518),(-21757574346970227,-16318180760227671),(-8610882487532389,-5244727114145332),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 9, 6, 2, 1, 8, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit

def boxR12RLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-5919981710178518,-5381801554707744),(-21757574346970227,-16318180760227671),(-8610882487532389,-5244727114145332),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR12RLRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-5919981710178518,-5381801554707744),(-21757574346970227,-19037877553598949),(-8610882487532389,-5244727114145332),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR12RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RLRL : EfficientHigh.check ruleR12RLRL boxR12RLRL = true := by decide +kernel

theorem areaR12RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRL boxR12RLRL).symm.trans geometryR12RLRL) hit

def boxR12RLRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-5919981710178518,-5381801554707744),(-19037877553598949,-16318180760227671),(-8610882487532389,-5244727114145332),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR12RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRR : EfficientHigh.check ruleR12RLRR boxR12RLRR = true := by decide +kernel

theorem areaR12RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRR boxR12RLRR).symm.trans geometryR12RLRR) hit

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLR 5 hit with left | right
  · exact areaR12RLRL p w left
  · exact areaR12RLRR p w right

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 4 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-5381801554707744,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5244727114145332),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR12RRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-5381801554707744,-4843621399236970),(-21757574346970227,-16318180760227671),(-8610882487532389,-5244727114145332),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR12RRLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-5381801554707744,-4843621399236970),(-21757574346970227,-19037877553598949),(-8610882487532389,-5244727114145332),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR12RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RRLL : EfficientHigh.check ruleR12RRLL boxR12RRLL = true := by decide +kernel

theorem areaR12RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLL boxR12RRLL).symm.trans geometryR12RRLL) hit

def boxR12RRLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-5381801554707744,-4843621399236970),(-19037877553598949,-16318180760227671),(-8610882487532389,-5244727114145332),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR12RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,0) .done (.branch (1,3) .done .done)) .done)

theorem geometryR12RRLR : EfficientHigh.check ruleR12RRLR boxR12RRLR = true := by decide +kernel

theorem areaR12RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLR boxR12RRLR).symm.trans geometryR12RRLR) hit

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRL 5 hit with left | right
  · exact areaR12RRLL p w left
  · exact areaR12RRLR p w right

def boxR12RRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5244727114145332),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR12RRRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-5244727114145332),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR12RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RRRL : EfficientHigh.check ruleR12RRRL boxR12RRRL = true := by decide +kernel

theorem areaR12RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRL boxR12RRRL).symm.trans geometryR12RRRL) hit

def boxR12RRRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-5244727114145332),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR12RRRRL : Box := [(57772941641565597,58362461454234633),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-5244727114145332),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR12RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RRRRL : EfficientHigh.check ruleR12RRRRL boxR12RRRRL = true := by decide +kernel

theorem areaR12RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRRL boxR12RRRRL).symm.trans geometryR12RRRRL) hit

def boxR12RRRRR : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-5244727114145332),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR12RRRRRL : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-6927804800838861),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR12RRRRRLL : Box := [(58362461454234633,58951981266903670),(360786125353450453,364323244229464673),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-6927804800838861),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR12RRRRRLLL : Box := [(58362461454234633,58951981266903670),(360786125353450453,364323244229464673),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-6927804800838861),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR12RRRRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RRRRRLLL : EfficientHigh.check ruleR12RRRRRLLL boxR12RRRRRLLL = true := by decide +kernel

theorem areaR12RRRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRRRLLL boxR12RRRRRLLL).symm.trans geometryR12RRRRRLLL) hit

def boxR12RRRRRLLR : Box := [(58362461454234633,58951981266903670),(360786125353450453,364323244229464673),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-6927804800838861),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR12RRRRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR12RRRRRLLR : EfficientHigh.check ruleR12RRRRRLLR boxR12RRRRRLLR = true := by decide +kernel

theorem areaR12RRRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRRRLLR boxR12RRRRRLLR).symm.trans geometryR12RRRRRLLR) hit

theorem areaR12RRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRRRLL 2 hit with left | right
  · exact areaR12RRRRRLLL p w left
  · exact areaR12RRRRRLLR p w right

def boxR12RRRRRLR : Box := [(58362461454234633,58951981266903670),(364323244229464673,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-6927804800838861),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR12RRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RRRRRLR : EfficientHigh.check ruleR12RRRRRLR boxR12RRRRRLR = true := by decide +kernel

theorem areaR12RRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRRRLR boxR12RRRRRLR).symm.trans geometryR12RRRRRLR) hit

theorem areaR12RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRRRL 1 hit with left | right
  · exact areaR12RRRRRLL p w left
  · exact areaR12RRRRRLR p w right

def boxR12RRRRRR : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-19037877553598949,-16318180760227671),(-6927804800838861,-5244727114145332),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR12RRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RRRRRR : EfficientHigh.check ruleR12RRRRRR boxR12RRRRRR = true := by decide +kernel

theorem areaR12RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRRRR boxR12RRRRRR).symm.trans geometryR12RRRRRR) hit

theorem areaR12RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRRR 6 hit with left | right
  · exact areaR12RRRRRL p w left
  · exact areaR12RRRRRR p w right

theorem areaR12RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRR 0 hit with left | right
  · exact areaR12RRRRL p w left
  · exact areaR12RRRRR p w right

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRR 5 hit with left | right
  · exact areaR12RRRL p w left
  · exact areaR12RRRR p w right

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 4 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 4 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (768,15125,20,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4972023708356913),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13L : Box := [(56593902016227524,57772941641565597),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4972023708356913),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4972023708356913),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done (.branch (2,0) .done (.branch (1,3) .done .done))) .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (768,15125,24,0) = some boxR13 := by native_decide

def boxR14 : Box := [(58951981266903670,61310060517579817),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-5381801554707744,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-5238150417537491),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (768,15156,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-5650891632443131,-5381801554707744),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15L : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-5650891632443131,-5381801554707744),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15LL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-5650891632443131,-5381801554707744),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit

def boxR15LR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5650891632443131,-5381801554707744),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15LRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5650891632443131,-5381801554707744),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15LRLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5650891632443131,-5381801554707744),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR15LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 8, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15LRLL : EfficientHigh.check ruleR15LRLL boxR15LRLL = true := by decide +kernel

theorem areaR15LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLL boxR15LRLL).symm.trans geometryR15LRLL) hit

def boxR15LRLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5650891632443131,-5381801554707744),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR15LRLRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5650891632443131,-5381801554707744),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR15LRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LRLRL : EfficientHigh.check ruleR15LRLRL boxR15LRLRL = true := by decide +kernel

theorem areaR15LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLRL boxR15LRLRL).symm.trans geometryR15LRLRL) hit

def boxR15LRLRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5650891632443131,-5381801554707744),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR15LRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LRLRR : EfficientHigh.check ruleR15LRLRR boxR15LRLRR = true := by decide +kernel

theorem areaR15LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLRR boxR15LRLRR).symm.trans geometryR15LRLRR) hit

theorem areaR15LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRLR 8 hit with left | right
  · exact areaR15LRLRL p w left
  · exact areaR15LRLRR p w right

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRL 7 hit with left | right
  · exact areaR15LRLL p w left
  · exact areaR15LRLR p w right

def boxR15LRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5650891632443131,-5381801554707744),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 5 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 3 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-5650891632443131,-5381801554707744),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (768,15186,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0768B005
