import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0778B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-27196967933712784,-21757574346970227),(4305441243766194,4843621399236968),(-24477271140341506,-21757574346970227),(-3308883997645711,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (778,291,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-24477271140341506,-21757574346970227),(-3293834769130890,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (778,291,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-24477271140341506,-21757574346970227),(-2731114679434559,0),(-10878787173485114,-5439393586742557),(4305441243766194,7374821651500521)]

def boxR02L : Box := [(56593902016227524,57772941641565597),(360786125353450453,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-24477271140341506,-21757574346970227),(-2731114679434559,0),(-10878787173485114,-5439393586742557),(4305441243766194,7374821651500521)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-24477271140341506,-21757574346970227),(-2731114679434559,0),(-10878787173485114,-5439393586742557),(4305441243766194,7374821651500521)]

def boxR02RL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,5381801554707742),(-24477271140341506,-21757574346970227),(-2731114679434559,0),(-10878787173485114,-5439393586742557),(4305441243766194,7374821651500521)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(5381801554707742,6458161865649291),(-24477271140341506,-21757574346970227),(-2731114679434559,0),(-10878787173485114,-5439393586742557),(4305441243766194,7374821651500521)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 9, 6, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 4 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (778,291,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,14148475504056880),(-32636361520455340,-27196967933712784),(4305441243766194,6458161865649291),(-24477271140341506,-21757574346970227),(-4180767194561772,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(56593902016227524,57772941641565597),(353711887601422013,360786125353450453),(0,14148475504056880),(-32636361520455340,-27196967933712784),(4305441243766194,6458161865649291),(-24477271140341506,-21757574346970227),(-4180767194561772,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,14148475504056880),(-32636361520455340,-27196967933712784),(4305441243766194,6458161865649291),(-24477271140341506,-21757574346970227),(-4180767194561772,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (778,291,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,14148475504056880),(-32636361520455340,-27196967933712784),(4305441243766194,6458161865649291),(-24477271140341506,-21757574346970227),(-3937743591181635,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(56593902016227524,57772941641565597),(360786125353450453,367860363105478894),(0,14148475504056880),(-32636361520455340,-27196967933712784),(4305441243766194,6458161865649291),(-24477271140341506,-21757574346970227),(-3937743591181635,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,14148475504056880),(-32636361520455340,-27196967933712784),(4305441243766194,6458161865649291),(-24477271140341506,-21757574346970227),(-3937743591181635,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (778,291,6,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(56593902016227524,57772941641565597),(360786125353450453,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,5381801554707742),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,4843621399236968),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit

def boxR05RLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4843621399236968,5381801554707742),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RLRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-27196967933712784,-21757574346970227),(4843621399236968,5381801554707742),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RLRL : EfficientHigh.check ruleR05RLRL boxR05RLRL = true := by decide +kernel

theorem areaR05RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRL boxR05RLRL).symm.trans geometryR05RLRL) hit

def boxR05RLRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-27196967933712784,-21757574346970227),(4843621399236968,5381801554707742),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RLRRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-27196967933712784,-24477271140341506),(4843621399236968,5381801554707742),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RLRRLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-27196967933712784,-24477271140341506),(4843621399236968,5381801554707742),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05RLRRLLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-27196967933712784,-24477271140341506),(4843621399236968,5381801554707742),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05RLRRLLLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-27196967933712784,-24477271140341506),(4843621399236968,5381801554707742),(-24477271140341506,-21757574346970227),(-3293830445675247,-1646915222837624),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05RLRRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 7, 1, 11]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05RLRRLLLL : EfficientHigh.check ruleR05RLRRLLLL boxR05RLRRLLLL = true := by decide +kernel

theorem areaR05RLRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRRLLLL boxR05RLRRLLLL).symm.trans geometryR05RLRRLLLL) hit

def boxR05RLRRLLLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-27196967933712784,-24477271140341506),(4843621399236968,5381801554707742),(-24477271140341506,-21757574346970227),(-1646915222837624,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05RLRRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05RLRRLLLR : EfficientHigh.check ruleR05RLRRLLLR boxR05RLRRLLLR = true := by decide +kernel

theorem areaR05RLRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRRLLLR boxR05RLRRLLLR).symm.trans geometryR05RLRRLLLR) hit

theorem areaR05RLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLRRLLL 6 hit with left | right
  · exact areaR05RLRRLLLL p w left
  · exact areaR05RLRRLLLR p w right

def boxR05RLRRLLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-27196967933712784,-24477271140341506),(4843621399236968,5381801554707742),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05RLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 7, 1, 11]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05RLRRLLR : EfficientHigh.check ruleR05RLRRLLR boxR05RLRRLLR = true := by decide +kernel

theorem areaR05RLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRRLLR boxR05RLRRLLR).symm.trans geometryR05RLRRLLR) hit

theorem areaR05RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLRRLL 8 hit with left | right
  · exact areaR05RLRRLLL p w left
  · exact areaR05RLRRLLR p w right

def boxR05RLRRLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-27196967933712784,-24477271140341506),(4843621399236968,5381801554707742),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05RLRRLR : FullHigh.Rule := .corner [⟨⟨54422884352366592,[11, 4, 5, 6, 7, 1]⟩,.terminal⟩,⟨⟨17634709685561344,[4, 5, 6, 1, 11]⟩,.terminal⟩] .done

theorem geometryR05RLRRLR : EfficientHigh.check ruleR05RLRRLR boxR05RLRRLR = true := by decide +kernel

theorem areaR05RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRRLR boxR05RLRRLR).symm.trans geometryR05RLRRLR) hit

theorem areaR05RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLRRL 7 hit with left | right
  · exact areaR05RLRRLL p w left
  · exact areaR05RLRRLR p w right

def boxR05RLRRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(4843621399236968,5381801554707742),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RLRRR : EfficientHigh.check ruleR05RLRRR boxR05RLRRR = true := by decide +kernel

theorem areaR05RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRRR boxR05RLRRR).symm.trans geometryR05RLRRR) hit

theorem areaR05RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLRR 3 hit with left | right
  · exact areaR05RLRRL p w left
  · exact areaR05RLRRR p w right

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLR 2 hit with left | right
  · exact areaR05RLRL p w left
  · exact areaR05RLRR p w right

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 4 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(5381801554707742,6458161865649291),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(5381801554707742,5919981710178516),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RRLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-27196967933712784,-21757574346970227),(5381801554707742,5919981710178516),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RRLL : EfficientHigh.check ruleR05RRLL boxR05RRLL = true := by decide +kernel

theorem areaR05RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLL boxR05RRLL).symm.trans geometryR05RRLL) hit

def boxR05RRLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-27196967933712784,-21757574346970227),(5381801554707742,5919981710178516),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RRLRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-27196967933712784,-24477271140341506),(5381801554707742,5919981710178516),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RRLRLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-27196967933712784,-24477271140341506),(5381801554707742,5919981710178516),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05RRLRLLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-27196967933712784,-24477271140341506),(5381801554707742,5919981710178516),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05RRLRLLLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-27196967933712784,-24477271140341506),(5381801554707742,5919981710178516),(-24477271140341506,-21757574346970227),(-3293830445675247,-1646915222837624),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05RRLRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 7, 1, 11]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05RRLRLLLL : EfficientHigh.check ruleR05RRLRLLLL boxR05RRLRLLLL = true := by decide +kernel

theorem areaR05RRLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLRLLLL boxR05RRLRLLLL).symm.trans geometryR05RRLRLLLL) hit

def boxR05RRLRLLLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-27196967933712784,-24477271140341506),(5381801554707742,5919981710178516),(-24477271140341506,-21757574346970227),(-1646915222837624,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05RRLRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05RRLRLLLR : EfficientHigh.check ruleR05RRLRLLLR boxR05RRLRLLLR = true := by decide +kernel

theorem areaR05RRLRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLRLLLR boxR05RRLRLLLR).symm.trans geometryR05RRLRLLLR) hit

theorem areaR05RRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRLRLLL 6 hit with left | right
  · exact areaR05RRLRLLLL p w left
  · exact areaR05RRLRLLLR p w right

def boxR05RRLRLLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-27196967933712784,-24477271140341506),(5381801554707742,5919981710178516),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05RRLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 7, 1, 11]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05RRLRLLR : EfficientHigh.check ruleR05RRLRLLR boxR05RRLRLLR = true := by decide +kernel

theorem areaR05RRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLRLLR boxR05RRLRLLR).symm.trans geometryR05RRLRLLR) hit

theorem areaR05RRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRLRLL 8 hit with left | right
  · exact areaR05RRLRLLL p w left
  · exact areaR05RRLRLLR p w right

def boxR05RRLRLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-27196967933712784,-24477271140341506),(5381801554707742,5919981710178516),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05RRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 7, 1, 11]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05RRLRLR : EfficientHigh.check ruleR05RRLRLR boxR05RRLRLR = true := by decide +kernel

theorem areaR05RRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLRLR boxR05RRLRLR).symm.trans geometryR05RRLRLR) hit

theorem areaR05RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRLRL 7 hit with left | right
  · exact areaR05RRLRLL p w left
  · exact areaR05RRLRLR p w right

def boxR05RRLRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(5381801554707742,5919981710178516),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05RRLRR : FullHigh.Rule := .corner [⟨⟨52227889189660672,[5, 6, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨19829704848267264,[5, 6, 1, 11, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (2,1) (.branch (2,3) (.branch (2,0) .done .done) .done) .done))

theorem geometryR05RRLRR : EfficientHigh.check ruleR05RRLRR boxR05RRLRR = true := by decide +kernel

theorem areaR05RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLRR boxR05RRLRR).symm.trans geometryR05RRLRR) hit

theorem areaR05RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRLR 3 hit with left | right
  · exact areaR05RRLRL p w left
  · exact areaR05RRLRR p w right

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRL 2 hit with left | right
  · exact areaR05RRLL p w left
  · exact areaR05RRLR p w right

def boxR05RRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(5919981710178516,6458161865649291),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RRRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-27196967933712784,-21757574346970227),(5919981710178516,6458161865649291),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 7, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RRRL : EfficientHigh.check ruleR05RRRL boxR05RRRL = true := by decide +kernel

theorem areaR05RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRL boxR05RRRL).symm.trans geometryR05RRRL) hit

def boxR05RRRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-27196967933712784,-21757574346970227),(5919981710178516,6458161865649291),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (2,3) (.branch (2,0) .done .done) .done) .done))

theorem geometryR05RRRR : EfficientHigh.check ruleR05RRRR boxR05RRRR = true := by decide +kernel

theorem areaR05RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRR boxR05RRRR).symm.trans geometryR05RRRR) hit

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRR 2 hit with left | right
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

theorem source_R05 : stationaryView.lookup (778,291,8,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,7782696456792808)]

def boxR06L : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,7782696456792808)]

def boxR06LL : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,5381801554707742),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,7782696456792808)]

def boxR06LLL : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,4843621399236968),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,7782696456792808)]

def boxR06LLLL : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,4843621399236968),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,3891348228396404)]

def boxR06LLLLL : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,4843621399236968),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,3891348228396404)]

def ruleR06LLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,3) .done .done))

theorem geometryR06LLLLL : EfficientHigh.check ruleR06LLLLL boxR06LLLLL = true := by decide +kernel

theorem areaR06LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLLL boxR06LLLLL).symm.trans geometryR06LLLLL) hit

def boxR06LLLLR : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,4843621399236968),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,3891348228396404)]

def ruleR06LLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR06LLLLR : EfficientHigh.check ruleR06LLLLR boxR06LLLLR = true := by decide +kernel

theorem areaR06LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLLR boxR06LLLLR).symm.trans geometryR06LLLLR) hit

theorem areaR06LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLLL 0 hit with left | right
  · exact areaR06LLLLL p w left
  · exact areaR06LLLLR p w right

def boxR06LLLR : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,4843621399236968),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(3891348228396404,7782696456792808)]

def ruleR06LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06LLLR : EfficientHigh.check ruleR06LLLR boxR06LLLR = true := by decide +kernel

theorem areaR06LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLR boxR06LLLR).symm.trans geometryR06LLLR) hit

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLL 8 hit with left | right
  · exact areaR06LLLL p w left
  · exact areaR06LLLR p w right

def boxR06LLR : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4843621399236968,5381801554707742),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,7782696456792808)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨44290964407238400,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨22046037849707776,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨5720591780981760,[4, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 4 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(5381801554707742,6458161865649291),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,7782696456792808)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨44290964407238400,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨22046037849707776,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨5720591780981760,[4, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,7782696456792808)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨44290964407238400,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨22046037849707776,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨5720591780981760,[4, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (778,330,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,7207728017261910)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨35125867112902912,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨36931726925025024,[4, 0, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (778,330,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR08L : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR08LL : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,5381801554707742),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR08LLL : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,5381801554707742),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨46819571227718400,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨19249189763754752,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨5988833046454784,[4, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit

def boxR08LLR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,5381801554707742),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 0 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(5381801554707742,6458161865649291),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨44290964407238400,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨22046037849707776,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨5720591780981760,[4, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨44290964407238400,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨22046037849707776,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨5720591780981760,[4, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (778,330,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR09L : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 7, 1, 8]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨44290964407238400,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨22046037849707776,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨5720591780981760,[4, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (778,330,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR10L : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR10LL : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,5381801554707742),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR10LLL : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,5381801554707742),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨46819571227718400,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨19249189763754752,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨5988833046454784,[4, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit

def boxR10LLR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,5381801554707742),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 0 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(5381801554707742,6458161865649291),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨44290964407238400,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨22046037849707776,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨5720591780981760,[4, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨44290964407238400,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨22046037849707776,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨5720591780981760,[4, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (778,330,5,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR11L : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR11LL : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR11LLL : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨46819571227718400,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨19249189763754752,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨5988833046454784,[4, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit

def boxR11LLR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 7, 1, 8]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 0 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨44290964407238400,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨22046037849707776,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨5720591780981760,[4, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 4 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨44290964407238400,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨22046037849707776,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨5720591780981760,[4, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (778,330,6,0) = some boxR11 := by native_decide

def boxR12 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(-4040888272439406,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12L : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(1076360310941548,1614540466412322),(-21757574346970227,-19037877553598949),(-4040888272439406,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(1076360310941548,1614540466412322),(-19037877553598949,-16318180760227671),(-4040888272439406,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(1076360310941548,1614540466412322),(-19037877553598949,-16318180760227671),(-4040888272439406,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(1076360310941548,1614540466412322),(-19037877553598949,-16318180760227671),(-4040888272439406,0),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(1076360310941548,1614540466412322),(-19037877553598949,-16318180760227671),(-4040888272439406,0),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit

def boxR12RRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(1076360310941548,1614540466412322),(-19037877553598949,-16318180760227671),(-4040888272439406,0),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR12RRRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(1076360310941548,1614540466412322),(-19037877553598949,-16318180760227671),(-4040888272439406,-2020444136219703),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR12RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12RRRL : EfficientHigh.check ruleR12RRRL boxR12RRRL = true := by decide +kernel

theorem areaR12RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRL boxR12RRRL).symm.trans geometryR12RRRL) hit

def boxR12RRRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(1076360310941548,1614540466412322),(-19037877553598949,-16318180760227671),(-2020444136219703,0),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR12RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RRRR : EfficientHigh.check ruleR12RRRR boxR12RRRR = true := by decide +kernel

theorem areaR12RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRR boxR12RRRR).symm.trans geometryR12RRRR) hit

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRR 6 hit with left | right
  · exact areaR12RRRL p w left
  · exact areaR12RRRR p w right

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 0 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (778,408,5,0) = some boxR12 := by native_decide

def boxR13 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(538180155470774,1076360310941548),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13L : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(538180155470774,1076360310941548),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(538180155470774,1076360310941548),(-19037877553598949,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(538180155470774,1076360310941548),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit

def boxR13RR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(538180155470774,1076360310941548),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (778,408,6,0) = some boxR13 := by native_decide

def boxR14 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(0,538180155470774),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14L : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(0,538180155470774),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(0,538180155470774),(-19037877553598949,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (1,1) .done .done) .done) .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (778,408,7,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15L : Box := [(56593902016227524,57772941641565597),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,538180155470774),(-16318180760227671,-10878787173485114),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RLLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,538180155470774),(-16318180760227671,-13598483966856393),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RLLLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-19037877553598949),(0,538180155470774),(-16318180760227671,-13598483966856393),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RLLLLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-19037877553598949),(0,538180155470774),(-16318180760227671,-13598483966856393),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR15RLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 7, 1, 11, 8, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RLLLLL : EfficientHigh.check ruleR15RLLLLL boxR15RLLLLL = true := by decide +kernel

theorem areaR15RLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLLLLL boxR15RLLLLL).symm.trans geometryR15RLLLLL) hit

def boxR15RLLLLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-19037877553598949),(0,538180155470774),(-16318180760227671,-13598483966856393),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15RLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15RLLLLR : EfficientHigh.check ruleR15RLLLLR boxR15RLLLLR = true := by decide +kernel

theorem areaR15RLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLLLLR boxR15RLLLLR).symm.trans geometryR15RLLLLR) hit

theorem areaR15RLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLLLL 8 hit with left | right
  · exact areaR15RLLLLL p w left
  · exact areaR15RLLLLR p w right

def boxR15RLLLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(0,538180155470774),(-16318180760227671,-13598483966856393),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RLLLRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(0,538180155470774),(-16318180760227671,-13598483966856393),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR15RLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 7, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RLLLRL : EfficientHigh.check ruleR15RLLLRL boxR15RLLLRL = true := by decide +kernel

theorem areaR15RLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLLLRL boxR15RLLLRL).symm.trans geometryR15RLLLRL) hit

def boxR15RLLLRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(0,538180155470774),(-16318180760227671,-13598483966856393),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR15RLLLRRL : Box := [(57772941641565597,58362461454234633),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(0,538180155470774),(-16318180760227671,-13598483966856393),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15RLLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RLLLRRL : EfficientHigh.check ruleR15RLLLRRL boxR15RLLLRRL = true := by decide +kernel

theorem areaR15RLLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLLLRRL boxR15RLLLRRL).symm.trans geometryR15RLLLRRL) hit

def boxR15RLLLRRR : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(0,538180155470774),(-16318180760227671,-13598483966856393),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR15RLLLRRRL : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(0,538180155470774),(-16318180760227671,-13598483966856393),(-8369656721123498,-6337548982444847),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15RLLLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15RLLLRRRL : EfficientHigh.check ruleR15RLLLRRRL boxR15RLLLRRRL = true := by decide +kernel

theorem areaR15RLLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLLLRRRL boxR15RLLLRRRL).symm.trans geometryR15RLLLRRRL) hit

def boxR15RLLLRRRR : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(0,538180155470774),(-16318180760227671,-13598483966856393),(-6337548982444847,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15RLLLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RLLLRRRR : EfficientHigh.check ruleR15RLLLRRRR boxR15RLLLRRRR = true := by decide +kernel

theorem areaR15RLLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLLLRRRR boxR15RLLLRRRR).symm.trans geometryR15RLLLRRRR) hit

theorem areaR15RLLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLLLRRR 6 hit with left | right
  · exact areaR15RLLLRRRL p w left
  · exact areaR15RLLLRRRR p w right

theorem areaR15RLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLLLRR 0 hit with left | right
  · exact areaR15RLLLRRL p w left
  · exact areaR15RLLLRRR p w right

theorem areaR15RLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLLLR 8 hit with left | right
  · exact areaR15RLLLRL p w left
  · exact areaR15RLLLRR p w right

theorem areaR15RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLLL 3 hit with left | right
  · exact areaR15RLLLL p w left
  · exact areaR15RLLLR p w right

def boxR15RLLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,538180155470774),(-13598483966856393,-10878787173485114),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 7, 1, 11, 8, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RLLR : EfficientHigh.check ruleR15RLLR boxR15RLLR = true := by decide +kernel

theorem areaR15RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLLR boxR15RLLR).symm.trans geometryR15RLLR) hit

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLL 5 hit with left | right
  · exact areaR15RLLL p w left
  · exact areaR15RLLR p w right

def boxR15RLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(538180155470774,1076360310941548),(-16318180760227671,-10878787173485114),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RLRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RLRLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-19037877553598949),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RLRLLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-19037877553598949),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR15RLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 7, 1, 11, 8, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRLLL : EfficientHigh.check ruleR15RLRLLL boxR15RLRLLL = true := by decide +kernel

theorem areaR15RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLLL boxR15RLRLLL).symm.trans geometryR15RLRLLL) hit

def boxR15RLRLLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-19037877553598949),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15RLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (2,1) .done .done) .done))

theorem geometryR15RLRLLR : EfficientHigh.check ruleR15RLRLLR boxR15RLRLLR = true := by decide +kernel

theorem areaR15RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLLR boxR15RLRLLR).symm.trans geometryR15RLRLLR) hit

theorem areaR15RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRLL 8 hit with left | right
  · exact areaR15RLRLLL p w left
  · exact areaR15RLRLLR p w right

def boxR15RLRLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RLRLRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR15RLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 7, 1, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR15RLRLRL : EfficientHigh.check ruleR15RLRLRL boxR15RLRLRL = true := by decide +kernel

theorem areaR15RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLRL boxR15RLRLRL).symm.trans geometryR15RLRLRL) hit

def boxR15RLRLRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15RLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 7, 1, 11, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR15RLRLRR : EfficientHigh.check ruleR15RLRLRR boxR15RLRLRR = true := by decide +kernel

theorem areaR15RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLRR boxR15RLRLRR).symm.trans geometryR15RLRLRR) hit

theorem areaR15RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRLR 8 hit with left | right
  · exact areaR15RLRLRL p w left
  · exact areaR15RLRLRR p w right

theorem areaR15RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRL 3 hit with left | right
  · exact areaR15RLRLL p w left
  · exact areaR15RLRLR p w right

def boxR15RLRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RLRR : EfficientHigh.check ruleR15RLRR boxR15RLRR = true := by decide +kernel

theorem areaR15RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRR boxR15RLRR).symm.trans geometryR15RLRR) hit

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLR 5 hit with left | right
  · exact areaR15RLRL p w left
  · exact areaR15RLRR p w right

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 4 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 7, 1, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (2,0) .done (.branch (0,1) (.branch (2,1) .done .done) .done)))

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 4 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (778,408,10,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0778B000
