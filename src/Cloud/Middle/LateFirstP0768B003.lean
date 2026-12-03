import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-4305441243766195,-1916518710930530),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨38813467504332544,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨10524137924467968,[4, 2, 1, 11, 8]⟩,.terminal⟩,⟨⟨22719988609127424,[4, 9, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (768,11962,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,75458536021636699),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,-53821978714749),(-16318180760227671,-10878787173485114),(-10421367728260168,-8610882487532389),(-5439393586742557,0),(-2152720621883098,0)]

def boxR01L : Box := [(70742377520284405,75458536021636699),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,-1103271300298924),(-16318180760227671,-10878787173485114),(-10421367728260168,-8610882487532389),(-5439393586742557,0),(-2152720621883098,0)]

def boxR01LL : Box := [(70742377520284405,73100456770960552),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,-1103271300298924),(-16318180760227671,-10878787173485114),(-10421367728260168,-8610882487532389),(-5439393586742557,0),(-2152720621883098,0)]

def boxR01LLL : Box := [(70742377520284405,73100456770960552),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,-1627995961091011),(-16318180760227671,-10878787173485114),(-10421367728260168,-8610882487532389),(-5439393586742557,0),(-2152720621883098,0)]

def boxR01LLLL : Box := [(70742377520284405,73100456770960552),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,-1627995961091011),(-16318180760227671,-10878787173485114),(-10421367728260168,-8610882487532389),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR01LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 6, 7, 1, 11, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LLLL : EfficientHigh.check ruleR01LLLL boxR01LLLL = true := by decide +kernel

theorem areaR01LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLLL boxR01LLLL).symm.trans geometryR01LLLL) hit

def boxR01LLLR : Box := [(70742377520284405,73100456770960552),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,-1627995961091011),(-16318180760227671,-10878787173485114),(-10421367728260168,-8610882487532389),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR01LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 3]⟩,.terminal⟩] .done

theorem geometryR01LLLR : EfficientHigh.check ruleR01LLLR boxR01LLLR = true := by decide +kernel

theorem areaR01LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLLR boxR01LLLR).symm.trans geometryR01LLLR) hit

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLL 1 hit with left | right
  · exact areaR01LLLL p w left
  · exact areaR01LLLR p w right

def boxR01LLR : Box := [(70742377520284405,73100456770960552),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-1627995961091011,-1103271300298924),(-16318180760227671,-10878787173485114),(-10421367728260168,-8610882487532389),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 4 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(73100456770960552,75458536021636699),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,-1103271300298924),(-16318180760227671,-10878787173485114),(-10421367728260168,-8610882487532389),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 0 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(70742377520284405,75458536021636699),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-1103271300298924,-53821978714749),(-16318180760227671,-10878787173485114),(-10421367728260168,-8610882487532389),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (768,11962,6,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def boxR02LL : Box := [(70742377520284405,73100456770960552),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def boxR02LLL : Box := [(70742377520284405,73100456770960552),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def boxR02LLLL : Box := [(70742377520284405,73100456770960552),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR02LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LLLL : EfficientHigh.check ruleR02LLLL boxR02LLLL = true := by decide +kernel

theorem areaR02LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLL boxR02LLLL).symm.trans geometryR02LLLL) hit

def boxR02LLLR : Box := [(70742377520284405,73100456770960552),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR02LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR02LLLR : EfficientHigh.check ruleR02LLLR boxR02LLLR = true := by decide +kernel

theorem areaR02LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLR boxR02LLLR).symm.trans geometryR02LLLR) hit

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLL 1 hit with left | right
  · exact areaR02LLLL p w left
  · exact areaR02LLLR p w right

def boxR02LLR : Box := [(70742377520284405,73100456770960552),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-1614540466412324,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 4 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(73100456770960552,75458536021636699),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 0 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,75458536021636699),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (768,11962,8,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63668139768255964,66026219018932111),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16562427901554571,-12916323731298583),(-3399620991714099,-2719696793371279),(-5381801554707744,-4305441243766195)]

def boxR03L : Box := [(63668139768255964,66026219018932111),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16562427901554571,-12916323731298583),(-3399620991714099,-2719696793371279),(-5381801554707744,-4843621399236970)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨54819771276479744,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨13002676435799040,[9, 2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨4235146325649152,[0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(63668139768255964,66026219018932111),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16562427901554571,-12916323731298583),(-3399620991714099,-2719696793371279),(-4843621399236970,-4305441243766195)]

def boxR03RL : Box := [(63668139768255964,64847179393594037),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16562427901554571,-12916323731298583),(-3399620991714099,-2719696793371279),(-4843621399236970,-4305441243766195)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨54819771276479744,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨13002676435799040,[9, 2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨4235146325649152,[0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(64847179393594037,66026219018932111),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16562427901554571,-12916323731298583),(-3399620991714099,-2719696793371279),(-4843621399236970,-4305441243766195)]

def boxR03RRL : Box := [(64847179393594037,66026219018932111),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16562427901554571,-12916323731298583),(-3399620991714099,-3059658892542689),(-4843621399236970,-4305441243766195)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨54819771276479744,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨13002676435799040,[9, 2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨4235146325649152,[0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit

def boxR03RRR : Box := [(64847179393594037,66026219018932111),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16562427901554571,-12916323731298583),(-3059658892542689,-2719696793371279),(-4843621399236970,-4305441243766195)]

def boxR03RRRL : Box := [(64847179393594037,66026219018932111),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16562427901554571,-14739375816426577),(-3059658892542689,-2719696793371279),(-4843621399236970,-4305441243766195)]

def ruleR03RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRL : EfficientHigh.check ruleR03RRRL boxR03RRRL = true := by decide +kernel

theorem areaR03RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRL boxR03RRRL).symm.trans geometryR03RRRL) hit

def boxR03RRRR : Box := [(64847179393594037,66026219018932111),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-14739375816426577,-12916323731298583),(-3059658892542689,-2719696793371279),(-4843621399236970,-4305441243766195)]

def ruleR03RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03RRRR : EfficientHigh.check ruleR03RRRR boxR03RRRR = true := by decide +kernel

theorem areaR03RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRR boxR03RRRR).symm.trans geometryR03RRRR) hit

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRR 6 hit with left | right
  · exact areaR03RRRL p w left
  · exact areaR03RRRR p w right

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 7 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 0 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (768,12336,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9311608001906100,-8610882487532389),(-13598483966856393,-10878787173485114),(-8610882487532389,-7120433844964661),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨54819771276479744,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨13002676435799040,[9, 2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨4235146325649152,[0, 9, 2, 10, 1]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done (.branch (0,0) (.branch (0,2) (.branch (2,3) .done .done) .done) .done))))

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (768,12336,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(62489100142917890,63668139768255964),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-4419507289228328,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(62489100142917890,63668139768255964),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-12378143575827809),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-4419507289228328,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨32211206713478912,[9, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨15296580720373248,[2, 1, 11, 12, 4, 9]⟩,.terminal⟩,⟨⟨2626409255287808,[4, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨21923397348787968,[9, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(62489100142917890,63668139768255964),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-4419507289228328,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(62489100142917890,63078619955586927),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-4419507289228328,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨32211206713478912,[9, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨15296580720373248,[2, 1, 11, 12, 4, 9]⟩,.terminal⟩,⟨⟨2626409255287808,[4, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨21923397348787968,[9, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(63078619955586927,63668139768255964),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-4419507289228328,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR05RRL : Box := [(63078619955586927,63668139768255964),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-4419507289228328,-4249526239642623),(-4305441243766195,-2152720621883098)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨32211206713478912,[9, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨15296580720373248,[2, 1, 11, 12, 4, 9]⟩,.terminal⟩,⟨⟨2626409255287808,[4, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨21923397348787968,[9, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit

def boxR05RRR : Box := [(63078619955586927,63668139768255964),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-4249526239642623,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR05RRRL : Box := [(63078619955586927,63668139768255964),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-4249526239642623,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR05RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RRRL : EfficientHigh.check ruleR05RRRL boxR05RRRL = true := by decide +kernel

theorem areaR05RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRL boxR05RRRL).symm.trans geometryR05RRRL) hit

def boxR05RRRR : Box := [(63078619955586927,63668139768255964),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-4249526239642623,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR05RRRRL : Box := [(63078619955586927,63668139768255964),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12378143575827809,-12109053498092422),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-4249526239642623,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR05RRRRL : FullHigh.Rule := .corner [⟨⟨32211206713478912,[9, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨15296580720373248,[2, 1, 11, 12, 4, 9]⟩,.terminal⟩,⟨⟨2626409255287808,[4, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨21923397348787968,[9, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RRRRL : EfficientHigh.check ruleR05RRRRL boxR05RRRRL = true := by decide +kernel

theorem areaR05RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRL boxR05RRRRL).symm.trans geometryR05RRRRL) hit

def boxR05RRRRR : Box := [(63078619955586927,63668139768255964),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12109053498092422,-11839963420357035),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-4249526239642623,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR05RRRRRL : Box := [(63078619955586927,63668139768255964),(350174768725407793,353711887601422013),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-12109053498092422,-11839963420357035),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-4249526239642623,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR05RRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR05RRRRRL : EfficientHigh.check ruleR05RRRRRL boxR05RRRRRL = true := by decide +kernel

theorem areaR05RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRRL boxR05RRRRRL).symm.trans geometryR05RRRRRL) hit

def boxR05RRRRRR : Box := [(63078619955586927,63668139768255964),(350174768725407793,353711887601422013),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-12109053498092422,-11839963420357035),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-4249526239642623,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR05RRRRRR : FullHigh.Rule := .corner [⟨⟨26280484971830016,[9, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨12914815813671168,[2, 1, 11, 12, 4, 9]⟩,.terminal⟩,⟨⟨3503052171116032,[4, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨29359241081310720,[4, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR05RRRRRR : EfficientHigh.check ruleR05RRRRRR boxR05RRRRRR = true := by decide +kernel

theorem areaR05RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRRR boxR05RRRRRR).symm.trans geometryR05RRRRRR) hit

theorem areaR05RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRRRR 2 hit with left | right
  · exact areaR05RRRRRL p w left
  · exact areaR05RRRRRR p w right

theorem areaR05RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRRR 4 hit with left | right
  · exact areaR05RRRRL p w left
  · exact areaR05RRRRR p w right

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRR 5 hit with left | right
  · exact areaR05RRRL p w left
  · exact areaR05RRRR p w right

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 7 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 0 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (768,12483,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(64847179393594037,66026219018932111),(350174768725407793,353711887601422013),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-16318180760227671,-14958332363542032),(-12812606912744151,-10763603109415486),(-5439393586742557,-4079545190056918),(-3498171010560034,-3229080932824647)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (768,12500,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(63668139768255964,66026219018932111),(351943328163414903,353711887601422013),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(-11839963420357035,-10763603109415486),(-16318180760227671,-14958332363542032),(-12859490465728989,-10763603109415486),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR07L : Box := [(63668139768255964,66026219018932111),(351943328163414903,353711887601422013),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(-11839963420357035,-10763603109415486),(-16318180760227671,-14958332363542032),(-12859490465728989,-10763603109415486),(-5439393586742557,-4759469388399738),(-3229080932824647,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨21016481207117312,[5, 9, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨51041112830810624,[6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(63668139768255964,66026219018932111),(351943328163414903,353711887601422013),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(-11839963420357035,-10763603109415486),(-16318180760227671,-14958332363542032),(-12859490465728989,-10763603109415486),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR07RL : Box := [(63668139768255964,66026219018932111),(351943328163414903,352827607882418458),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(-11839963420357035,-10763603109415486),(-16318180760227671,-14958332363542032),(-12859490465728989,-10763603109415486),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨21016481207117312,[5, 9, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨51041112830810624,[6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(63668139768255964,66026219018932111),(352827607882418458,353711887601422013),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(-11839963420357035,-10763603109415486),(-16318180760227671,-14958332363542032),(-12859490465728989,-10763603109415486),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR07RRL : Box := [(63668139768255964,66026219018932111),(352827607882418458,353711887601422013),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(-11839963420357035,-11301783264886261),(-16318180760227671,-14958332363542032),(-12859490465728989,-10763603109415486),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨21016481207117312,[5, 9, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨51041112830810624,[6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit

def boxR07RRR : Box := [(63668139768255964,66026219018932111),(352827607882418458,353711887601422013),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(-11301783264886261,-10763603109415486),(-16318180760227671,-14958332363542032),(-12859490465728989,-10763603109415486),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 4 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (768,12502,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10698656879333161,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-5878034822961218),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) .done .done)))

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (768,12661,8,0) = some boxR08 := by native_decide

def boxR09 : Box := [(63668139768255964,66026219018932111),(350174768725407793,353711887601422013),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-12916323731298583,-11839963420357035),(-14958332363542032,-13598483966856393),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR09L : Box := [(63668139768255964,66026219018932111),(350174768725407793,353711887601422013),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-12916323731298583,-11839963420357035),(-14958332363542032,-13598483966856393),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨59454136349487616,[9, 2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨12603457688440320,[9, 2, 10, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(63668139768255964,66026219018932111),(350174768725407793,353711887601422013),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-12916323731298583,-11839963420357035),(-14958332363542032,-13598483966856393),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (768,12928,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-8610882487532389,-7059473120408574),(-4079545190056918,-2719696793371279),(-2421810699618486,-2152720621883098)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (768,14003,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-18014150631358494,-16318180760227671),(-12893687558707508,-11568090838627872),(-16123898354606669,-14141277609785444),(-13759886852605857,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-1189031006131133)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (768,14826,25,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12579177778010164,-10763603109415486),(-20383500159925635,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def boxR12L : Box := [(56593902016227524,57772941641565597),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12579177778010164,-10763603109415486),(-20383500159925635,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12579177778010164,-10763603109415486),(-20383500159925635,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def boxR12RL : Box := [(57772941641565597,58362461454234633),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12579177778010164,-10763603109415486),(-20383500159925635,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12579177778010164,-10763603109415486),(-20383500159925635,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def boxR12RRL : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12579177778010164,-11671390443712825),(-20383500159925635,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 7, 1, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit

def boxR12RRR : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11671390443712825,-10763603109415486),(-20383500159925635,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def boxR12RRRL : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11671390443712825,-10763603109415486),(-20383500159925635,-18350840460076653),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def ruleR12RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 7, 1, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RRRL : EfficientHigh.check ruleR12RRRL boxR12RRRL = true := by decide +kernel

theorem areaR12RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRL boxR12RRRL).symm.trans geometryR12RRRL) hit

def boxR12RRRR : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11671390443712825,-10763603109415486),(-18350840460076653,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def boxR12RRRRL : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11671390443712825,-11217496776564156),(-18350840460076653,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def boxR12RRRRLL : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11671390443712825,-11444443610138491),(-18350840460076653,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def ruleR12RRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 2, 7, 1, 12]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done (.branch (2,1) .done .done)))

theorem geometryR12RRRRLL : EfficientHigh.check ruleR12RRRRLL boxR12RRRRLL = true := by decide +kernel

theorem areaR12RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRRLL boxR12RRRRLL).symm.trans geometryR12RRRRLL) hit

def boxR12RRRRLR : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11444443610138491,-11217496776564156),(-18350840460076653,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def boxR12RRRRLRL : Box := [(58362461454234633,58951981266903670),(360786125353450453,364323244229464673),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11444443610138491,-11217496776564156),(-18350840460076653,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def ruleR12RRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RRRRLRL : EfficientHigh.check ruleR12RRRRLRL boxR12RRRRLRL = true := by decide +kernel

theorem areaR12RRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRRLRL boxR12RRRRLRL).symm.trans geometryR12RRRRLRL) hit

def boxR12RRRRLRR : Box := [(58362461454234633,58951981266903670),(364323244229464673,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11444443610138491,-11217496776564156),(-18350840460076653,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def boxR12RRRRLRRL : Box := [(58362461454234633,58951981266903670),(364323244229464673,367860363105478894),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-11444443610138491,-11217496776564156),(-18350840460076653,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def ruleR12RRRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 7, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR12RRRRLRRL : EfficientHigh.check ruleR12RRRRLRRL boxR12RRRRLRRL = true := by decide +kernel

theorem areaR12RRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRRLRRL boxR12RRRRLRRL).symm.trans geometryR12RRRRLRRL) hit

def boxR12RRRRLRRR : Box := [(58362461454234633,58951981266903670),(364323244229464673,367860363105478894),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-11444443610138491,-11217496776564156),(-18350840460076653,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def ruleR12RRRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RRRRLRRR : EfficientHigh.check ruleR12RRRRLRRR boxR12RRRRLRRR = true := by decide +kernel

theorem areaR12RRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRRLRRR boxR12RRRRLRRR).symm.trans geometryR12RRRRLRRR) hit

theorem areaR12RRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRRLRR 2 hit with left | right
  · exact areaR12RRRRLRRL p w left
  · exact areaR12RRRRLRRR p w right

theorem areaR12RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRRLR 1 hit with left | right
  · exact areaR12RRRRLRL p w left
  · exact areaR12RRRRLRR p w right

theorem areaR12RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRRL 4 hit with left | right
  · exact areaR12RRRRLL p w left
  · exact areaR12RRRRLR p w right

def boxR12RRRRR : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11217496776564156,-10763603109415486),(-18350840460076653,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def boxR12RRRRRL : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11217496776564156,-10990549942989821),(-18350840460076653,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def boxR12RRRRRLL : Box := [(58362461454234633,58951981266903670),(360786125353450453,364323244229464673),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11217496776564156,-10990549942989821),(-18350840460076653,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def ruleR12RRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RRRRRLL : EfficientHigh.check ruleR12RRRRRLL boxR12RRRRRLL = true := by decide +kernel

theorem areaR12RRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRRRLL boxR12RRRRRLL).symm.trans geometryR12RRRRRLL) hit

def boxR12RRRRRLR : Box := [(58362461454234633,58951981266903670),(364323244229464673,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11217496776564156,-10990549942989821),(-18350840460076653,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def boxR12RRRRRLRL : Box := [(58362461454234633,58951981266903670),(364323244229464673,367860363105478894),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-11217496776564156,-10990549942989821),(-18350840460076653,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def ruleR12RRRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 7, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR12RRRRRLRL : EfficientHigh.check ruleR12RRRRRLRL boxR12RRRRRLRL = true := by decide +kernel

theorem areaR12RRRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRRRLRL boxR12RRRRRLRL).symm.trans geometryR12RRRRRLRL) hit

def boxR12RRRRRLRR : Box := [(58362461454234633,58951981266903670),(364323244229464673,367860363105478894),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-11217496776564156,-10990549942989821),(-18350840460076653,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def ruleR12RRRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RRRRRLRR : EfficientHigh.check ruleR12RRRRRLRR boxR12RRRRRLRR = true := by decide +kernel

theorem areaR12RRRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRRRLRR boxR12RRRRRLRR).symm.trans geometryR12RRRRRLRR) hit

theorem areaR12RRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRRRLR 2 hit with left | right
  · exact areaR12RRRRRLRL p w left
  · exact areaR12RRRRRLRR p w right

theorem areaR12RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRRRL 1 hit with left | right
  · exact areaR12RRRRRLL p w left
  · exact areaR12RRRRRLR p w right

def boxR12RRRRRR : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10990549942989821,-10763603109415486),(-18350840460076653,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def boxR12RRRRRRL : Box := [(58362461454234633,58951981266903670),(360786125353450453,364323244229464673),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10990549942989821,-10763603109415486),(-18350840460076653,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def ruleR12RRRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RRRRRRL : EfficientHigh.check ruleR12RRRRRRL boxR12RRRRRRL = true := by decide +kernel

theorem areaR12RRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRRRRL boxR12RRRRRRL).symm.trans geometryR12RRRRRRL) hit

def boxR12RRRRRRR : Box := [(58362461454234633,58951981266903670),(364323244229464673,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10990549942989821,-10763603109415486),(-18350840460076653,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def boxR12RRRRRRRL : Box := [(58362461454234633,58951981266903670),(364323244229464673,367860363105478894),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-10990549942989821,-10763603109415486),(-18350840460076653,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def ruleR12RRRRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 7, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR12RRRRRRRL : EfficientHigh.check ruleR12RRRRRRRL boxR12RRRRRRRL = true := by decide +kernel

theorem areaR12RRRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRRRRRL boxR12RRRRRRRL).symm.trans geometryR12RRRRRRRL) hit

def boxR12RRRRRRRR : Box := [(58362461454234633,58951981266903670),(364323244229464673,367860363105478894),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10990549942989821,-10763603109415486),(-18350840460076653,-16318180760227671),(-15742645227431694,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-328948681390664)]

def ruleR12RRRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12RRRRRRRR : EfficientHigh.check ruleR12RRRRRRRR boxR12RRRRRRRR = true := by decide +kernel

theorem areaR12RRRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRRRRRR boxR12RRRRRRRR).symm.trans geometryR12RRRRRRRR) hit

theorem areaR12RRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRRRRR 2 hit with left | right
  · exact areaR12RRRRRRRL p w left
  · exact areaR12RRRRRRRR p w right

theorem areaR12RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRRRR 1 hit with left | right
  · exact areaR12RRRRRRL p w left
  · exact areaR12RRRRRRR p w right

theorem areaR12RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRRR 4 hit with left | right
  · exact areaR12RRRRRL p w left
  · exact areaR12RRRRRR p w right

theorem areaR12RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRR 4 hit with left | right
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
  rcases closedChildren_cover (nativeCoord p) boxR12R 0 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (768,14826,28,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12888584439897742,-10763603109415486),(-21274088787678002,-16318180760227671),(-12916323731298583,-10704007876266417),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13L : Box := [(56593902016227524,57772941641565597),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12888584439897742,-10763603109415486),(-21274088787678002,-16318180760227671),(-12916323731298583,-10704007876266417),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12888584439897742,-10763603109415486),(-21274088787678002,-16318180760227671),(-12916323731298583,-10704007876266417),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12888584439897742,-10763603109415486),(-21274088787678002,-18796134773952837),(-12916323731298583,-10704007876266417),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 1, 8, 12, 0]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit

def boxR13RR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12888584439897742,-10763603109415486),(-18796134773952837,-16318180760227671),(-12916323731298583,-10704007876266417),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RRL : Box := [(57772941641565597,58362461454234633),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12888584439897742,-10763603109415486),(-18796134773952837,-16318180760227671),(-12916323731298583,-10704007876266417),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit

def boxR13RRR : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12888584439897742,-10763603109415486),(-18796134773952837,-16318180760227671),(-12916323731298583,-10704007876266417),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RRRL : Box := [(58362461454234633,58951981266903670),(360786125353450453,364323244229464673),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12888584439897742,-10763603109415486),(-18796134773952837,-16318180760227671),(-12916323731298583,-10704007876266417),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RRRLL : Box := [(58362461454234633,58951981266903670),(360786125353450453,364323244229464673),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-12888584439897742,-10763603109415486),(-18796134773952837,-16318180760227671),(-12916323731298583,-10704007876266417),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 12]⟩,.terminal⟩] .done

theorem geometryR13RRRLL : EfficientHigh.check ruleR13RRRLL boxR13RRRLL = true := by decide +kernel

theorem areaR13RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLL boxR13RRRLL).symm.trans geometryR13RRRLL) hit

def boxR13RRRLR : Box := [(58362461454234633,58951981266903670),(360786125353450453,364323244229464673),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-12888584439897742,-10763603109415486),(-18796134773952837,-16318180760227671),(-12916323731298583,-10704007876266417),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RRRLRL : Box := [(58362461454234633,58951981266903670),(360786125353450453,364323244229464673),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-12888584439897742,-10763603109415486),(-18796134773952837,-16318180760227671),(-12916323731298583,-10704007876266417),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RRRLRLL : Box := [(58362461454234633,58951981266903670),(360786125353450453,364323244229464673),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-12888584439897742,-10763603109415486),(-18796134773952837,-16318180760227671),(-12916323731298583,-10704007876266417),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR13RRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRLRLL : EfficientHigh.check ruleR13RRRLRLL boxR13RRRLRLL = true := by decide +kernel

theorem areaR13RRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLRLL boxR13RRRLRLL).symm.trans geometryR13RRRLRLL) hit

def boxR13RRRLRLR : Box := [(58362461454234633,58951981266903670),(360786125353450453,364323244229464673),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-12888584439897742,-10763603109415486),(-18796134773952837,-16318180760227671),(-12916323731298583,-10704007876266417),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR13RRRLRLR : FullHigh.Rule := .corner [⟨⟨3396929263211264,[6, 2, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨37895548413692416,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨9635507693511936,[0, 6, 2, 1, 8, 12]⟩,.terminal⟩,⟨⟨21129608667512320,[6, 2, 1, 11, 12, 0]⟩,.terminal⟩] .done

theorem geometryR13RRRLRLR : EfficientHigh.check ruleR13RRRLRLR boxR13RRRLRLR = true := by decide +kernel

theorem areaR13RRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLRLR boxR13RRRLRLR).symm.trans geometryR13RRRLRLR) hit

theorem areaR13RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLRL 7 hit with left | right
  · exact areaR13RRRLRLL p w left
  · exact areaR13RRRLRLR p w right

def boxR13RRRLRR : Box := [(58362461454234633,58951981266903670),(360786125353450453,364323244229464673),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-12888584439897742,-10763603109415486),(-18796134773952837,-16318180760227671),(-12916323731298583,-10704007876266417),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13RRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRLRR : EfficientHigh.check ruleR13RRRLRR boxR13RRRLRR = true := by decide +kernel

theorem areaR13RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLRR boxR13RRRLRR).symm.trans geometryR13RRRLRR) hit

theorem areaR13RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLR 3 hit with left | right
  · exact areaR13RRRLRL p w left
  · exact areaR13RRRLRR p w right

theorem areaR13RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRL 2 hit with left | right
  · exact areaR13RRRLL p w left
  · exact areaR13RRRLR p w right

def boxR13RRRR : Box := [(58362461454234633,58951981266903670),(364323244229464673,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12888584439897742,-10763603109415486),(-18796134773952837,-16318180760227671),(-12916323731298583,-10704007876266417),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRR : EfficientHigh.check ruleR13RRRR boxR13RRRR = true := by decide +kernel

theorem areaR13RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRR boxR13RRRR).symm.trans geometryR13RRRR) hit

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRR 1 hit with left | right
  · exact areaR13RRRL p w left
  · exact areaR13RRRR p w right

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 0 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (768,14826,32,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14L : Box := [(56593902016227524,57772941641565597),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-5439393586742557),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RLL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-12378143575827809),(-10878787173485114,-5439393586742557),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨25554925525646592,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46502668512281344,[0, 9, 2, 1, 12]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,1) (.branch (2,0) .done .done) .done))

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit

def boxR14RLR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12378143575827809,-11839963420357035),(-10878787173485114,-5439393586742557),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RLRL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12378143575827809,-11839963420357035),(-10878787173485114,-8159090380113836),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RLRLL : Box := [(57772941641565597,58362461454234633),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12378143575827809,-11839963420357035),(-10878787173485114,-8159090380113836),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RLRLL : EfficientHigh.check ruleR14RLRLL boxR14RLRLL = true := by decide +kernel

theorem areaR14RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRLL boxR14RLRLL).symm.trans geometryR14RLRLL) hit

def boxR14RLRLR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12378143575827809,-11839963420357035),(-10878787173485114,-8159090380113836),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RLRLRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12378143575827809,-12109053498092422),(-10878787173485114,-8159090380113836),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RLRLRLL : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12378143575827809,-12109053498092422),(-10878787173485114,-8159090380113836),(-12199289421666268,-10405085954599329),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RLRLRLL : EfficientHigh.check ruleR14RLRLRLL boxR14RLRLRLL = true := by decide +kernel

theorem areaR14RLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRLRLL boxR14RLRLRLL).symm.trans geometryR14RLRLRLL) hit

def boxR14RLRLRLR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12378143575827809,-12109053498092422),(-10878787173485114,-8159090380113836),(-10405085954599329,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RLRLRLR : EfficientHigh.check ruleR14RLRLRLR boxR14RLRLRLR = true := by decide +kernel

theorem areaR14RLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRLRLR boxR14RLRLRLR).symm.trans geometryR14RLRLRLR) hit

theorem areaR14RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRLRL 6 hit with left | right
  · exact areaR14RLRLRLL p w left
  · exact areaR14RLRLRLR p w right

def boxR14RLRLRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12109053498092422,-11839963420357035),(-10878787173485114,-8159090380113836),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RLRLRRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12109053498092422,-11839963420357035),(-10878787173485114,-8159090380113836),(-12199289421666268,-10405085954599329),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RLRLRRL : EfficientHigh.check ruleR14RLRLRRL boxR14RLRLRRL = true := by decide +kernel

theorem areaR14RLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRLRRL boxR14RLRLRRL).symm.trans geometryR14RLRLRRL) hit

def boxR14RLRLRRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12109053498092422,-11839963420357035),(-10878787173485114,-8159090380113836),(-10405085954599329,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RLRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RLRLRRR : EfficientHigh.check ruleR14RLRLRRR boxR14RLRLRRR = true := by decide +kernel

theorem areaR14RLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRLRRR boxR14RLRLRRR).symm.trans geometryR14RLRLRRR) hit

theorem areaR14RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRLRR 6 hit with left | right
  · exact areaR14RLRLRRL p w left
  · exact areaR14RLRLRRR p w right

theorem areaR14RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRLR 4 hit with left | right
  · exact areaR14RLRLRL p w left
  · exact areaR14RLRLRR p w right

theorem areaR14RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRL 0 hit with left | right
  · exact areaR14RLRLL p w left
  · exact areaR14RLRLR p w right

def boxR14RLRR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12378143575827809,-11839963420357035),(-8159090380113836,-5439393586742557),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RLRR : EfficientHigh.check ruleR14RLRR boxR14RLRR = true := by decide +kernel

theorem areaR14RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRR boxR14RLRR).symm.trans geometryR14RLRR) hit

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLR 5 hit with left | right
  · exact areaR14RLRL p w left
  · exact areaR14RLRR p w right

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 4 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-10878787173485114,-5439393586742557),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-10878787173485114,-5439393586742557),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRLL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-10878787173485114,-8159090380113836),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRLLL : Box := [(57772941641565597,58362461454234633),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-10878787173485114,-8159090380113836),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RRLLL : EfficientHigh.check ruleR14RRLLL boxR14RRLLL = true := by decide +kernel

theorem areaR14RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLL boxR14RRLLL).symm.trans geometryR14RRLLL) hit

def boxR14RRLLR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-10878787173485114,-8159090380113836),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRLLRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-11570873342621648),(-10878787173485114,-8159090380113836),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRLLRLL : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-11570873342621648),(-10878787173485114,-8159090380113836),(-12199289421666268,-10405085954599329),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RRLLRLL : EfficientHigh.check ruleR14RRLLRLL boxR14RRLLRLL = true := by decide +kernel

theorem areaR14RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLRLL boxR14RRLLRLL).symm.trans geometryR14RRLLRLL) hit

def boxR14RRLLRLR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-11570873342621648),(-10878787173485114,-8159090380113836),(-10405085954599329,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RRLLRLR : EfficientHigh.check ruleR14RRLLRLR boxR14RRLLRLR = true := by decide +kernel

theorem areaR14RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLRLR boxR14RRLLRLR).symm.trans geometryR14RRLLRLR) hit

theorem areaR14RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLLRL 6 hit with left | right
  · exact areaR14RRLLRLL p w left
  · exact areaR14RRLLRLR p w right

def boxR14RRLLRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11570873342621648,-11301783264886261),(-10878787173485114,-8159090380113836),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRLLRRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11570873342621648,-11301783264886261),(-10878787173485114,-8159090380113836),(-12199289421666268,-10405085954599329),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RRLLRRL : EfficientHigh.check ruleR14RRLLRRL boxR14RRLLRRL = true := by decide +kernel

theorem areaR14RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLRRL boxR14RRLLRRL).symm.trans geometryR14RRLLRRL) hit

def boxR14RRLLRRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11570873342621648,-11301783264886261),(-10878787173485114,-8159090380113836),(-10405085954599329,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RRLLRRR : EfficientHigh.check ruleR14RRLLRRR boxR14RRLLRRR = true := by decide +kernel

theorem areaR14RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLRRR boxR14RRLLRRR).symm.trans geometryR14RRLLRRR) hit

theorem areaR14RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLLRR 6 hit with left | right
  · exact areaR14RRLLRRL p w left
  · exact areaR14RRLLRRR p w right

theorem areaR14RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLLR 4 hit with left | right
  · exact areaR14RRLLRL p w left
  · exact areaR14RRLLRR p w right

theorem areaR14RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLL 0 hit with left | right
  · exact areaR14RRLLL p w left
  · exact areaR14RRLLR p w right

def boxR14RRLR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-8159090380113836,-5439393586742557),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RRLR : EfficientHigh.check ruleR14RRLR boxR14RRLR = true := by decide +kernel

theorem areaR14RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLR boxR14RRLR).symm.trans geometryR14RRLR) hit

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRL 5 hit with left | right
  · exact areaR14RRLL p w left
  · exact areaR14RRLR p w right

def boxR14RRR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-5439393586742557),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRRL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRRLL : Box := [(57772941641565597,58362461454234633),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RRRLL : EfficientHigh.check ruleR14RRRLL boxR14RRRLL = true := by decide +kernel

theorem areaR14RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLL boxR14RRRLL).symm.trans geometryR14RRRLL) hit

def boxR14RRRLR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRRLRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12199289421666268,-10405085954599329),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR14RRRLRL : EfficientHigh.check ruleR14RRRLRL boxR14RRRLRL = true := by decide +kernel

theorem areaR14RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLRL boxR14RRRLRL).symm.trans geometryR14RRRLRL) hit

def boxR14RRRLRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-10405085954599329,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RRRLRR : EfficientHigh.check ruleR14RRRLRR boxR14RRRLRR = true := by decide +kernel

theorem areaR14RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLRR boxR14RRRLRR).symm.trans geometryR14RRRLRR) hit

theorem areaR14RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRLR 6 hit with left | right
  · exact areaR14RRRLRL p w left
  · exact areaR14RRRLRR p w right

theorem areaR14RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRL 0 hit with left | right
  · exact areaR14RRRLL p w left
  · exact areaR14RRRLR p w right

def boxR14RRRR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-8159090380113836,-5439393586742557),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RRRR : EfficientHigh.check ruleR14RRRR boxR14RRRR = true := by decide +kernel

theorem areaR14RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRR boxR14RRRR).symm.trans geometryR14RRRR) hit

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRR 5 hit with left | right
  · exact areaR14RRRL p w left
  · exact areaR14RRRR p w right

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 4 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 4 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (768,14833,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12368354551677756,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15L : Box := [(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-5439393586742557),(-12368354551677756,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨17495940739745024,[12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨54561653298182912,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-10878787173485114,-5439393586742557),(-12368354551677756,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15RL : Box := [(58951981266903670,60131020892241743),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-10878787173485114,-5439393586742557),(-12368354551677756,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨17495940739745024,[12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨54561653298182912,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit

def boxR15RR : Box := [(60131020892241743,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-10878787173485114,-5439393586742557),(-12368354551677756,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15RRL : Box := [(60131020892241743,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-10878787173485114,-5439393586742557),(-12368354551677756,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨17495940739745024,[12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨54561653298182912,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit

def boxR15RRR : Box := [(60131020892241743,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-5439393586742557),(-12368354551677756,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15RRRL : Box := [(60131020892241743,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12368354551677756,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15RRRLL : Box := [(60131020892241743,60720540704910780),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12368354551677756,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15RRRLL : FullHigh.Rule := .corner [⟨⟨17495940739745024,[12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨54561653298182912,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15RRRLL : EfficientHigh.check ruleR15RRRLL boxR15RRRLL = true := by decide +kernel

theorem areaR15RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLL boxR15RRRLL).symm.trans geometryR15RRRLL) hit

def boxR15RRRLR : Box := [(60720540704910780,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12368354551677756,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15RRRLRL : Box := [(60720540704910780,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-11032693187150874),(-10878787173485114,-8159090380113836),(-12368354551677756,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15RRRLRL : FullHigh.Rule := .corner [⟨⟨17495940739745024,[12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨54561653298182912,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15RRRLRL : EfficientHigh.check ruleR15RRRLRL boxR15RRRLRL = true := by decide +kernel

theorem areaR15RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRL boxR15RRRLRL).symm.trans geometryR15RRRLRL) hit

def boxR15RRRLRR : Box := [(60720540704910780,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-11032693187150874,-10763603109415486),(-10878787173485114,-8159090380113836),(-12368354551677756,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15RRRLRRL : Box := [(60720540704910780,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-16318180760227671,-13598483966856393),(-11032693187150874,-10763603109415486),(-10878787173485114,-8159090380113836),(-12368354551677756,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15RRRLRRLL : Box := [(60720540704910780,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-16318180760227671,-13598483966856393),(-11032693187150874,-10763603109415486),(-10878787173485114,-8159090380113836),(-12368354551677756,-10489618519605073),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15RRRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15RRRLRRLL : EfficientHigh.check ruleR15RRRLRRLL boxR15RRRLRRLL = true := by decide +kernel

theorem areaR15RRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRRLL boxR15RRRLRRLL).symm.trans geometryR15RRRLRRLL) hit

def boxR15RRRLRRLR : Box := [(60720540704910780,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-16318180760227671,-13598483966856393),(-11032693187150874,-10763603109415486),(-10878787173485114,-8159090380113836),(-10489618519605073,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15RRRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15RRRLRRLR : EfficientHigh.check ruleR15RRRLRRLR boxR15RRRLRRLR = true := by decide +kernel

theorem areaR15RRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRRLR boxR15RRRLRRLR).symm.trans geometryR15RRRLRRLR) hit

theorem areaR15RRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRRL 6 hit with left | right
  · exact areaR15RRRLRRLL p w left
  · exact areaR15RRRLRRLR p w right

def boxR15RRRLRRR : Box := [(60720540704910780,61310060517579817),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(-16318180760227671,-13598483966856393),(-11032693187150874,-10763603109415486),(-10878787173485114,-8159090380113836),(-12368354551677756,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15RRRLRRR : FullHigh.Rule := .corner [⟨⟨17495940739745024,[12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨54561653298182912,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15RRRLRRR : EfficientHigh.check ruleR15RRRLRRR boxR15RRRLRRR = true := by decide +kernel

theorem areaR15RRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRRR boxR15RRRLRRR).symm.trans geometryR15RRRLRRR) hit

theorem areaR15RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRR 2 hit with left | right
  · exact areaR15RRRLRRL p w left
  · exact areaR15RRRLRRR p w right

theorem areaR15RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLR 4 hit with left | right
  · exact areaR15RRRLRL p w left
  · exact areaR15RRRLRR p w right

theorem areaR15RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRL 0 hit with left | right
  · exact areaR15RRRLL p w left
  · exact areaR15RRRLR p w right

def boxR15RRRR : Box := [(60131020892241743,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-8159090380113836,-5439393586742557),(-12368354551677756,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)

theorem geometryR15RRRR : EfficientHigh.check ruleR15RRRR boxR15RRRR = true := by decide +kernel

theorem areaR15RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRR boxR15RRRR).symm.trans geometryR15RRRR) hit

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRR 5 hit with left | right
  · exact areaR15RRRL p w left
  · exact areaR15RRRR p w right

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 4 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 0 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (768,14835,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0768B003
