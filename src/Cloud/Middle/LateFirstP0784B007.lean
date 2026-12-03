import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0784B007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨69635220718395392,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2422373319532544,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR00RL : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR00RLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-16318180760227671,-13598483966856393),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨69635220718395392,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2422373319532544,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit

def boxR00RLR : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-13598483966856393,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR00RLRL : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-13598483966856393,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]

def ruleR00RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRL : EfficientHigh.check ruleR00RLRL boxR00RLRL = true := by decide +kernel

theorem areaR00RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRL boxR00RLRL).symm.trans geometryR00RLRL) hit

def boxR00RLRR : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-13598483966856393,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,0)]

def ruleR00RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRR : EfficientHigh.check ruleR00RLRR boxR00RLRR = true := by decide +kernel

theorem areaR00RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRR boxR00RLRR).symm.trans geometryR00RLRR) hit

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLR 6 hit with left | right
  · exact areaR00RLRL p w left
  · exact areaR00RLRR p w right

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0),(2719696793371278,5439393586742556),(-8610882487532389,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨69635220718395392,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2422373319532544,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (784,12729,13,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-15400125939355867,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR01L : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-15400125939355867,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨69635220718395392,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2422373319532544,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-15400125939355867,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR01RL : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-15400125939355867,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR01RLL : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-13598483966856393),(-15400125939355867,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨69635220718395392,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2422373319532544,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit

def boxR01RLR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-13598483966856393,-10878787173485114),(-15400125939355867,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨67632393410895360,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨4425200627032576,[2, 1, 11, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 3 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-15400125939355867,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(2719696793371278,5439393586742556),(-8610882487532389,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨69635220718395392,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2422373319532544,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (784,12729,14,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-15400125939355867,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-821151047833657),(0,5439393586742556),(-8610882487532389,0)]

def boxR02L : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-15400125939355867,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-821151047833657),(0,5439393586742556),(-8610882487532389,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨69635220718395392,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2422373319532544,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-15400125939355867,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-821151047833657),(0,5439393586742556),(-8610882487532389,0)]

def boxR02RL : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-15400125939355867,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-821151047833657),(0,2719696793371278),(-8610882487532389,0)]

def boxR02RLL : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-13598483966856393),(-15400125939355867,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-821151047833657),(0,2719696793371278),(-8610882487532389,0)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨69635220718395392,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2422373319532544,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit

def boxR02RLR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-13598483966856393,-10878787173485114),(-15400125939355867,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-821151047833657),(0,2719696793371278),(-8610882487532389,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨66767155577571328,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨5290438460356608,[2, 1, 11, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 3 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-15400125939355867,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-821151047833657),(2719696793371278,5439393586742556),(-8610882487532389,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨69635220718395392,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2422373319532544,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (784,12729,15,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-776102801768966),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (784,12729,16,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (784,12729,17,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-1130392697830888),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (784,12729,18,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(-12728321865573927,-8610882487532389),(-5439393586742557,0),(-13105020232229765,-8610882487532389),(0,2719696793371278),(-4305441243766195,-606108128794388)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (784,12753,8,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-6458161865649292,-4305441243766195)]

def boxR07L : Box := [(70742377520284405,73100456770960552),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-6458161865649292,-4305441243766195)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-6458161865649292,-4305441243766195)]

def boxR07RL : Box := [(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,15917034942063990),(-21757574346970227,-20397725950284588),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-6458161865649292,-4305441243766195)]

def boxR07RLL : Box := [(73100456770960552,74279496396298625),(360786125353450453,367860363105478894),(14148475504056880,15917034942063990),(-21757574346970227,-20397725950284588),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-6458161865649292,-4305441243766195)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit

def boxR07RLR : Box := [(74279496396298625,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,15917034942063990),(-21757574346970227,-20397725950284588),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-6458161865649292,-4305441243766195)]

def boxR07RLRL : Box := [(74279496396298625,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,15917034942063990),(-21757574346970227,-20397725950284588),(-8610882487532389,-4305441243766195),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-6458161865649292,-4305441243766195)]

def ruleR07RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR07RLRL : EfficientHigh.check ruleR07RLRL boxR07RLRL = true := by decide +kernel

theorem areaR07RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRL boxR07RLRL).symm.trans geometryR07RLRL) hit

def boxR07RLRR : Box := [(74279496396298625,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,15917034942063990),(-21757574346970227,-20397725950284588),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-6458161865649292,-4305441243766195)]

def ruleR07RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RLRR : EfficientHigh.check ruleR07RLRR boxR07RLRR = true := by decide +kernel

theorem areaR07RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRR boxR07RLRR).symm.trans geometryR07RLRR) hit

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RLR 5 hit with left | right
  · exact areaR07RLRL p w left
  · exact areaR07RLRR p w right

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 0 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(15917034942063990,17685594380071100),(-21757574346970227,-20397725950284588),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-6458161865649292,-4305441243766195)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (784,12763,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(-20397725950284588,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(-20397725950284588,-19037877553598949),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(-20397725950284588,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨38071682862445824,[10, 1, 11, 4, 0, 2]⟩,.terminal⟩,⟨⟨33985911175482112,[10, 1, 11, 3, 4, 0, 2]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (784,12807,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(-12044265434429010,-10763603109415486),(-16318180760227671,-13598483966856393),(-15682557840915347,-12916323731298583),(1359848396685639,2719696793371278),(-8321249870600699,-6458161865649292)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 4, 6, 2, 7, 10, 1, 8]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (784,12878,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(-12059470307346953,-10763603109415486),(-13598483966856393,-10878787173485114),(-15839233388207954,-12916323731298583),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 4, 6, 2, 7, 10, 1, 8]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (784,12878,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(74869016208967662,75458536021636699),(350174768725407793,353711887601422013),(14148475504056880,15917034942063990),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-10172525474161469,-8610882487532389),(1359848396685639,1699810495857048),(-3229080932824647,-2690900777353873)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (784,13112,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(-17678029156913310,-16318180760227671),(-7226885249212834,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-5925784508226391),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨45593294074543872,[10, 1, 3, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨26464299963384064,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (784,13138,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(-17678029156913310,-16318180760227671),(-7261233663138833,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-5225605190415487),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨45593294074543872,[10, 1, 3, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨26464299963384064,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (784,13138,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(14148475504056880,15032755223060435),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-7169011471985332,-4305441243766195)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (784,13181,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-15982857864068411,-12916323731298583),(2719696793371278,5439393586742556),(-7682658178414013,-4305441243766195)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (784,13181,6,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0784B007
