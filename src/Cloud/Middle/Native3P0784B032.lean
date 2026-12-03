import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0784B032
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-1076360310941549,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (784,4534,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def boxR01LL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-1076360310941549,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def boxR01LRL : Box := [(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR01LRL : native3View.lookup (784,4545,0,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,4545,0,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR01LRR : native3View.lookup (784,4545,1,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,4545,1,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 1 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (784,4545,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,1359848396685639),(-1076360310941549,0)]

def boxR02L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,1359848396685639),(-1076360310941549,0)]

def boxR02LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR02LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4]⟩,.terminal⟩] (.branch (1,0) (.branch (1,3) .done .done) .done)

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 1 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,1359848396685639),(-1076360310941549,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,1359848396685639),(-1076360310941549,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (784,4545,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR03RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR03RRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR03RRL : native3View.lookup (784,4571,0,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,4571,0,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 5 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (784,4571,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (784,4571,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR05LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR05LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,0)]

theorem exactR05LRL : native3View.lookup (784,4574,0,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,4574,0,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

theorem exactR05LRR : native3View.lookup (784,4574,1,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,4574,1,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR05RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR05RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11]⟩,.terminal⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR05RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

theorem exactR05RRR : native3View.lookup (784,4574,2,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,4574,2,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 6 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 4 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (784,4574,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR06LL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR06LRL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,0)]

theorem exactR06LRL : native3View.lookup (784,4574,3,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,4574,3,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 6 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR06RL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR06RLL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11]⟩,.terminal⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR06RRL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 6 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (784,4574,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR07LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR07LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,0)]

theorem exactR07LLR : native3View.lookup (784,4574,4,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,4574,4,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 4 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR07RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (784,4574,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR08LL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR08LLL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 4 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR08RL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (784,4574,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR09L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (784,4663,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR10L : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR10LL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR10RL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR10RLL : Box := [(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(68384298269608258,70742377520284405),(350174768725407793,353711887601422013),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR10RLR : native3View.lookup (784,4663,0,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,4663,0,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 1 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (784,4663,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR11L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR11LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (784,4690,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR12L : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR12LL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (784,4690,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,68384298269608258),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR13L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR13LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR13LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR13RL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR13RLL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR13RRL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (784,4742,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,68384298269608258),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR14L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR14RL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR14RLL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR14RLL : native3View.lookup (784,4846,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,4846,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (784,4846,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(68384298269608258,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR15RLL : native3View.lookup (784,4848,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,4848,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR15RLR : native3View.lookup (784,4848,1,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,4848,1,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR15RRL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR15RRL : native3View.lookup (784,4848,2,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,4848,2,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (784,4848,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0784B032
