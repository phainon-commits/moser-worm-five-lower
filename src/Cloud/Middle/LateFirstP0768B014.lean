import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(389083076361564214,396157314113592655),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,-849697384287723),(-12916323731298583,-11017426704990026),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (768,23363,11,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(389083076361564214,396157314113592655),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-11017425984414086),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01L : Box := [(56593902016227524,57772941641565597),(389083076361564214,396157314113592655),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-11017425984414086),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(57772941641565597,58951981266903670),(389083076361564214,396157314113592655),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-11017425984414086),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RL : Box := [(57772941641565597,58951981266903670),(389083076361564214,396157314113592655),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-12916323731298583,-11017425984414086),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(57772941641565597,58951981266903670),(389083076361564214,396157314113592655),(0,7074237752028440),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-11017425984414086),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 4 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (768,23363,12,0) = some boxR01 := by native_decide

def boxR02 : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-11636558523330831,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (768,23376,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03L : Box := [(56593902016227524,57772941641565597),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RLL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8072702332061615),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit

def boxR03RLR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8072702332061615,-7534522176590841),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RLRL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8072702332061615,-7534522176590841),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR03RLRL : EfficientHigh.check ruleR03RLRL boxR03RLRL = true := by decide +kernel

theorem areaR03RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRL boxR03RLRL).symm.trans geometryR03RLRL) hit

def boxR03RLRR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8072702332061615,-7534522176590841),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR03RLRR : EfficientHigh.check ruleR03RLRR boxR03RLRR = true := by decide +kernel

theorem areaR03RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRR boxR03RLRR).symm.trans geometryR03RLRR) hit

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLR 6 hit with left | right
  · exact areaR03RLRL p w left
  · exact areaR03RLRR p w right

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 4 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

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

theorem source_R03 : stationaryView.lookup (768,23380,8,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4588313417225245),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04L : Box := [(56593902016227524,57772941641565597),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4588313417225245),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4588313417225245),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RL : Box := [(57772941641565597,58362461454234633),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4588313417225245),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4588313417225245),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-8610882487532389,-4588313417225245),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RRLL : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-8610882487532389,-6599597952378817),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLL : EfficientHigh.check ruleR04RRLL boxR04RRLL = true := by decide +kernel

theorem areaR04RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLL boxR04RRLL).symm.trans geometryR04RRLL) hit

def boxR04RRLR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-6599597952378817,-4588313417225245),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLR : EfficientHigh.check ruleR04RRLR boxR04RRLR = true := by decide +kernel

theorem areaR04RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLR boxR04RRLR).symm.trans geometryR04RRLR) hit

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRL 6 hit with left | right
  · exact areaR04RRLL p w left
  · exact areaR04RRLR p w right

def boxR04RRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-7534522176590841,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4588313417225245),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 4 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 0 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (768,23380,9,0) = some boxR04 := by native_decide

def boxR05 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-8159090380113836,-5439393586742557),(-8610882487532389,-4554382937344666),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05L : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-8159090380113836,-5439393586742557),(-8610882487532389,-4554382937344666),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-8159090380113836,-5439393586742557),(-8610882487532389,-4554382937344666),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8072702332061615,-7803612254326228),(-8159090380113836,-5439393586742557),(-8610882487532389,-4554382937344666),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8072702332061615,-7803612254326228),(-8159090380113836,-5439393586742557),(-8610882487532389,-6582632712438528),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RLLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8072702332061615,-7803612254326228),(-8159090380113836,-5439393586742557),(-8610882487532389,-6582632712438528),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RLLL : EfficientHigh.check ruleR05RLLL boxR05RLLL = true := by decide +kernel

theorem areaR05RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLLL boxR05RLLL).symm.trans geometryR05RLLL) hit

def boxR05RLLR : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8072702332061615,-7803612254326228),(-8159090380113836,-5439393586742557),(-8610882487532389,-6582632712438528),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RLLR : EfficientHigh.check ruleR05RLLR boxR05RLLR = true := by decide +kernel

theorem areaR05RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLLR boxR05RLLR).symm.trans geometryR05RLLR) hit

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLL 1 hit with left | right
  · exact areaR05RLLL p w left
  · exact areaR05RLLR p w right

def boxR05RLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8072702332061615,-7803612254326228),(-8159090380113836,-5439393586742557),(-6582632712438528,-4554382937344666),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-7803612254326228,-7534522176590841),(-8159090380113836,-5439393586742557),(-8610882487532389,-4554382937344666),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-7803612254326228,-7534522176590841),(-8159090380113836,-5439393586742557),(-8610882487532389,-6582632712438528),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit

def boxR05RRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-7803612254326228,-7534522176590841),(-8159090380113836,-5439393586742557),(-6582632712438528,-4554382937344666),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 6 hit with left | right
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

theorem source_R05 : stationaryView.lookup (768,23410,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-5267420212235697),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06L : Box := [(56593902016227524,57772941641565597),(353711887601422013,360786125353450453),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-5267420212235697),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-5267420212235697),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-5439393586742557),(-8610882487532389,-5267420212235697),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-5267420212235697),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (768,23410,15,0) = some boxR06 := by native_decide

def boxR07 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-8839228679582939),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07L : Box := [(57772941641565597,58362461454234633),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-8839228679582939),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-8839228679582939),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RL : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-10877776205440761),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-10877776205440761,-8839228679582939),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RRL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-10877776205440761,-8839228679582939),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RRLL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-10877776205440761,-8839228679582939),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07RRLL : EfficientHigh.check ruleR07RRLL boxR07RRLL = true := by decide +kernel

theorem areaR07RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLL boxR07RRLL).symm.trans geometryR07RRLL) hit

def boxR07RRLR : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-10877776205440761,-8839228679582939),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07RRLR : EfficientHigh.check ruleR07RRLR boxR07RRLR = true := by decide +kernel

theorem areaR07RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLR boxR07RRLR).symm.trans geometryR07RRLR) hit

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRL 2 hit with left | right
  · exact areaR07RRLL p w left
  · exact areaR07RRLR p w right

def boxR07RRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-10877776205440761,-8839228679582939),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 1 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (768,23421,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-7534522176590841,-6996342021120067),(-19037877553598949,-16318180760227671),(-12916323731298583,-9153180734502430),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08L : Box := [(57772941641565597,58362461454234633),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-7534522176590841,-6996342021120067),(-19037877553598949,-16318180760227671),(-12916323731298583,-9153180734502430),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-7534522176590841,-6996342021120067),(-19037877553598949,-16318180760227671),(-12916323731298583,-9153180734502430),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08RL : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-7534522176590841,-7265432098855454),(-19037877553598949,-16318180760227671),(-12916323731298583,-9153180734502430),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08RLL : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-7534522176590841,-7265432098855454),(-19037877553598949,-16318180760227671),(-12916323731298583,-11034752232900507),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 7, 1, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit

def boxR08RLR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-7534522176590841,-7265432098855454),(-19037877553598949,-16318180760227671),(-11034752232900507,-9153180734502430),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 1, 8, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-7265432098855454,-6996342021120067),(-19037877553598949,-16318180760227671),(-12916323731298583,-9153180734502430),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08RRL : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-7265432098855454,-6996342021120067),(-19037877553598949,-16318180760227671),(-12916323731298583,-11034752232900507),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit

def boxR08RRR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-7265432098855454,-6996342021120067),(-19037877553598949,-16318180760227671),(-11034752232900507,-9153180734502430),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 1, 8, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 6 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 4 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (768,23421,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-12916323731298583,-9467086672561736),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09L : Box := [(57772941641565597,58362461454234633),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-12916323731298583,-9467086672561736),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-12916323731298583,-9467086672561736),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09RL : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8072702332061615,-7803612254326228),(-19037877553598949,-16318180760227671),(-12916323731298583,-9467086672561736),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09RLL : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8072702332061615,-7803612254326228),(-19037877553598949,-16318180760227671),(-12916323731298583,-11191705201930160),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 7, 1, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit

def boxR09RLR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8072702332061615,-7803612254326228),(-19037877553598949,-16318180760227671),(-11191705201930160,-9467086672561736),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 6 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-7803612254326228,-7534522176590841),(-19037877553598949,-16318180760227671),(-12916323731298583,-9467086672561736),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09RRL : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-7803612254326228,-7534522176590841),(-19037877553598949,-16318180760227671),(-12916323731298583,-11191705201930160),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 7, 1, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit

def boxR09RRR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-7803612254326228,-7534522176590841),(-19037877553598949,-16318180760227671),(-11191705201930160,-9467086672561736),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 1, 8, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 6 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 4 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (768,23421,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-12916323731298583,-9780955140672142),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10L : Box := [(57772941641565597,58362461454234633),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-12916323731298583,-9780955140672142),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-12916323731298583,-9780955140672142),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RL : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8341792409797002),(-19037877553598949,-16318180760227671),(-12916323731298583,-9780955140672142),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RLL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8341792409797002),(-19037877553598949,-16318180760227671),(-12916323731298583,-9780955140672142),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RLLL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-8341792409797002),(-19037877553598949,-16318180760227671),(-12916323731298583,-9780955140672142),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RLLLL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-8341792409797002),(-19037877553598949,-16318180760227671),(-12916323731298583,-11348639435985363),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10RLLLL : EfficientHigh.check ruleR10RLLLL boxR10RLLLL = true := by decide +kernel

theorem areaR10RLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLLLL boxR10RLLLL).symm.trans geometryR10RLLLL) hit

def boxR10RLLLR : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-8341792409797002),(-19037877553598949,-16318180760227671),(-11348639435985363,-9780955140672142),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 10, 1, 8, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10RLLLR : EfficientHigh.check ruleR10RLLLR boxR10RLLLR = true := by decide +kernel

theorem areaR10RLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLLLR boxR10RLLLR).symm.trans geometryR10RLLLR) hit

theorem areaR10RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLLL 6 hit with left | right
  · exact areaR10RLLLL p w left
  · exact areaR10RLLLR p w right

def boxR10RLLR : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8341792409797002),(-19037877553598949,-16318180760227671),(-12916323731298583,-9780955140672142),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RLLRL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8341792409797002),(-19037877553598949,-16318180760227671),(-12916323731298583,-11348639435985363),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR10RLLRL : EfficientHigh.check ruleR10RLLRL boxR10RLLRL = true := by decide +kernel

theorem areaR10RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLLRL boxR10RLLRL).symm.trans geometryR10RLLRL) hit

def boxR10RLLRR : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8341792409797002),(-19037877553598949,-16318180760227671),(-11348639435985363,-9780955140672142),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10RLLRR : EfficientHigh.check ruleR10RLLRR boxR10RLLRR = true := by decide +kernel

theorem areaR10RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLLRR boxR10RLLRR).symm.trans geometryR10RLLRR) hit

theorem areaR10RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLLR 6 hit with left | right
  · exact areaR10RLLRL p w left
  · exact areaR10RLLRR p w right

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLL 2 hit with left | right
  · exact areaR10RLLL p w left
  · exact areaR10RLLR p w right

def boxR10RLR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8341792409797002),(-19037877553598949,-16318180760227671),(-12916323731298583,-9780955140672142),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RLRL : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-8341792409797002),(-19037877553598949,-16318180760227671),(-12916323731298583,-9780955140672142),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RLRLL : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-8341792409797002),(-19037877553598949,-16318180760227671),(-12916323731298583,-11348639435985363),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RLRLL : EfficientHigh.check ruleR10RLRLL boxR10RLRLL = true := by decide +kernel

theorem areaR10RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRLL boxR10RLRLL).symm.trans geometryR10RLRLL) hit

def boxR10RLRLR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-8341792409797002),(-19037877553598949,-16318180760227671),(-11348639435985363,-9780955140672142),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 10, 1, 8, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10RLRLR : EfficientHigh.check ruleR10RLRLR boxR10RLRLR = true := by decide +kernel

theorem areaR10RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRLR boxR10RLRLR).symm.trans geometryR10RLRLR) hit

theorem areaR10RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRL 6 hit with left | right
  · exact areaR10RLRLL p w left
  · exact areaR10RLRLR p w right

def boxR10RLRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8341792409797002),(-19037877553598949,-16318180760227671),(-12916323731298583,-9780955140672142),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10RLRR : EfficientHigh.check ruleR10RLRR boxR10RLRR = true := by decide +kernel

theorem areaR10RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRR boxR10RLRR).symm.trans geometryR10RLRR) hit

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLR 2 hit with left | right
  · exact areaR10RLRL p w left
  · exact areaR10RLRR p w right

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 1 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8341792409797002,-8072702332061615),(-19037877553598949,-16318180760227671),(-12916323731298583,-9780955140672142),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8341792409797002,-8072702332061615),(-19037877553598949,-16318180760227671),(-12916323731298583,-9780955140672142),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRLL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8341792409797002,-8072702332061615),(-19037877553598949,-16318180760227671),(-12916323731298583,-9780955140672142),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRLLL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8341792409797002,-8072702332061615),(-19037877553598949,-16318180760227671),(-12916323731298583,-11348639435985363),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10RRLLL : EfficientHigh.check ruleR10RRLLL boxR10RRLLL = true := by decide +kernel

theorem areaR10RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLLL boxR10RRLLL).symm.trans geometryR10RRLLL) hit

def boxR10RRLLR : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8341792409797002,-8072702332061615),(-19037877553598949,-16318180760227671),(-11348639435985363,-9780955140672142),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10RRLLR : EfficientHigh.check ruleR10RRLLR boxR10RRLLR = true := by decide +kernel

theorem areaR10RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLLR boxR10RRLLR).symm.trans geometryR10RRLLR) hit

theorem areaR10RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLL 6 hit with left | right
  · exact areaR10RRLLL p w left
  · exact areaR10RRLLR p w right

def boxR10RRLR : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8341792409797002,-8072702332061615),(-19037877553598949,-16318180760227671),(-12916323731298583,-9780955140672142),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10RRLR : EfficientHigh.check ruleR10RRLR boxR10RRLR = true := by decide +kernel

theorem areaR10RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLR boxR10RRLR).symm.trans geometryR10RRLR) hit

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRL 2 hit with left | right
  · exact areaR10RRLL p w left
  · exact areaR10RRLR p w right

def boxR10RRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8341792409797002,-8072702332061615),(-19037877553598949,-16318180760227671),(-12916323731298583,-9780955140672142),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRRL : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8341792409797002,-8072702332061615),(-19037877553598949,-16318180760227671),(-12916323731298583,-9780955140672142),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRRLL : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8341792409797002,-8072702332061615),(-19037877553598949,-16318180760227671),(-12916323731298583,-11348639435985363),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RRRLL : EfficientHigh.check ruleR10RRRLL boxR10RRRLL = true := by decide +kernel

theorem areaR10RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLL boxR10RRRLL).symm.trans geometryR10RRRLL) hit

def boxR10RRRLR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8341792409797002,-8072702332061615),(-19037877553598949,-16318180760227671),(-11348639435985363,-9780955140672142),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 10, 1, 8, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10RRRLR : EfficientHigh.check ruleR10RRRLR boxR10RRRLR = true := by decide +kernel

theorem areaR10RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLR boxR10RRRLR).symm.trans geometryR10RRRLR) hit

theorem areaR10RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRL 6 hit with left | right
  · exact areaR10RRRLL p w left
  · exact areaR10RRRLR p w right

def boxR10RRRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8341792409797002,-8072702332061615),(-19037877553598949,-16318180760227671),(-12916323731298583,-9780955140672142),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10RRRR : EfficientHigh.check ruleR10RRRR boxR10RRRR = true := by decide +kernel

theorem areaR10RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRR boxR10RRRR).symm.trans geometryR10RRRR) hit

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRR 2 hit with left | right
  · exact areaR10RRRL p w left
  · exact areaR10RRRR p w right

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 1 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 4 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (768,23421,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8314926096147929),(-8072702332061615,-7534522176590841),(-13456979785700501,-10878787173485114),(-12224143527001830,-10344013901060452),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (768,23433,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8202396633842659),(-8610882487532389,-8072702332061615),(-13575514527892892,-10878787173485114),(-12657747937397240,-10601788414516093),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (768,23433,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-12916323731298583,-10603129406341139),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (768,23437,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-12916323731298583,-10962432349220280),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (768,23437,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-19037877553598949,-16318180760227671),(-11157483609369667,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (768,23445,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0768B014
