import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B215
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(-12916323731298583,-10763603109415486),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00RLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR00RLL : native3View.lookup (768,27305,4,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,27305,4,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 7 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,27305,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-12916323731298583,-10763603109415486),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01RRL : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

theorem exactR01RRL : native3View.lookup (768,27306,0,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,27306,0,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR01RRR : native3View.lookup (768,27306,1,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,27306,1,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,27306,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-12916323731298583,-10763603109415486),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RRL : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR02RRL : native3View.lookup (768,27306,2,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,27306,2,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR02RRR : native3View.lookup (768,27306,3,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,27306,3,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 7 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,27306,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(-12916323731298583,-10763603109415486),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RLL : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR03RLR : native3View.lookup (768,27306,4,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,27306,4,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 7 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,27306,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(-12916323731298583,-10763603109415486),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04RLL : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR04RLL : native3View.lookup (768,27306,5,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,27306,5,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 7 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,27306,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-10763603109415486,-9687242798473938),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

theorem exactR05RLL : native3View.lookup (768,27308,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,27308,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9687242798473938,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨7885237385584640,[1, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨18656028345845760,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨9845725861562368,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨10603633470931712,[2, 1, 11, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12472346468426496,[4, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2841603199770368,[12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9753019305806592,[1, 5, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) .done .done))

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 4 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05RRL : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-10763603109415486,-9687242798473938),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR05RRL : native3View.lookup (768,27308,1,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,27308,1,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9687242798473938,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨7885237385584640,[1, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨18656028345845760,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨9845725861562368,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨10603633470931712,[2, 1, 11, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12472346468426496,[4, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2841603199770368,[12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9753019305806592,[1, 5, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) .done .done))

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 4 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,27308,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨7885237385584640,[1, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨18656028345845760,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨9845725861562368,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨10603633470931712,[2, 1, 11, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12472346468426496,[4, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2841603199770368,[12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9753019305806592,[1, 5, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done (.branch (0,1) .done .done)) .done))

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,27308,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨7885237385584640,[1, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨18656028345845760,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨9845725861562368,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨10603633470931712,[2, 1, 11, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12472346468426496,[4, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2841603199770368,[12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9753019305806592,[1, 5, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done (.branch (0,1) (.branch (1,1) .done .done) .done)) .done))

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done (.branch (1,1) .done (.branch (0,1) .done .done))) .done)) .done) .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,27308,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR08L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-12916323731298583,-10763603109415486),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨4319872800278272,[2, 1, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨23225041748555008,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨20577074161583104,[10, 1, 11, 3, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4996773775885312,[10, 1, 11, 8, 5, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5088151754459392,[2, 1, 11, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10115716127845888,[2, 1, 8, 12, 0, 6]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3734963669320960,[1, 5, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) .done .done))

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-12916323731298583,-10763603109415486),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨4319872800278272,[2, 1, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨23225041748555008,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨20577074161583104,[10, 1, 11, 3, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4996773775885312,[10, 1, 11, 8, 5, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5088151754459392,[2, 1, 11, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10115716127845888,[2, 1, 8, 12, 0, 6]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3734963669320960,[1, 5, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 4 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,27310,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-12916323731298583,-10763603109415486),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨4319872800278272,[2, 1, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨23225041748555008,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨20577074161583104,[10, 1, 11, 3, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4996773775885312,[10, 1, 11, 8, 5, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5088151754459392,[2, 1, 11, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10115716127845888,[2, 1, 8, 12, 0, 6]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3734963669320960,[1, 5, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (2,3) (.branch (1,3) .done (.branch (0,1) (.branch (1,1) .done .done) .done)) .done) .done))

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 4 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,27310,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR10L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨4319872800278272,[2, 1, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨23225041748555008,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨20577074161583104,[10, 1, 11, 3, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4996773775885312,[10, 1, 11, 8, 5, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5088151754459392,[2, 1, 11, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10115716127845888,[2, 1, 8, 12, 0, 6]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3734963669320960,[1, 5, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done (.branch (0,3) .done .done)) .done))

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,27310,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,0)]

def boxR11L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(-12916323731298583,-10763603109415486),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-12916323731298583,-10763603109415486),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨4319872800278272,[2, 1, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨23225041748555008,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨20577074161583104,[10, 1, 11, 3, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4996773775885312,[10, 1, 11, 8, 5, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5088151754459392,[2, 1, 11, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10115716127845888,[2, 1, 8, 12, 0, 6]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3734963669320960,[1, 5, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-12916323731298583,-10763603109415486),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 2 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨4319872800278272,[2, 1, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨23225041748555008,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨20577074161583104,[10, 1, 11, 3, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4996773775885312,[10, 1, 11, 8, 5, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5088151754459392,[2, 1, 11, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10115716127845888,[2, 1, 8, 12, 0, 6]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3734963669320960,[1, 5, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done (.branch (0,3) (.branch (1,1) (.branch (2,2) (.branch (1,3) .done .done) .done) .done) .done)) .done))

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 4 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,27310,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR12L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨23609688771115008,[1, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12896405119716864,[2, 1, 3, 4, 0, 9, 6]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11103703928209920,[6, 2, 10, 1, 8, 12, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9768612870317056,[6, 2, 10, 1, 11, 5, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8967366654969600,[2, 1, 11, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5711816693599488,[0, 6, 2, 10, 1, 3, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (2,3) (.branch (0,1) (.branch (1,3) .done (.branch (2,0) (.branch (2,1) .done (.branch (2,2) (.branch (1,1) .done .done) .done)) .done)) .done) .done) .done))

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR12RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-12916323731298583,-10763603109415486),(-16998104958570491,-16318180760227671),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨23609688771115008,[1, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12896405119716864,[2, 1, 3, 4, 0, 9, 6]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11103703928209920,[6, 2, 10, 1, 8, 12, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9768612870317056,[6, 2, 10, 1, 11, 5, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8967366654969600,[2, 1, 11, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5711816693599488,[0, 6, 2, 10, 1, 3, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) .done .done))

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 4 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,27312,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,0)]

def boxR13L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨23609688771115008,[1, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12896405119716864,[2, 1, 3, 4, 0, 9, 6]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11103703928209920,[6, 2, 10, 1, 8, 12, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9768612870317056,[6, 2, 10, 1, 11, 5, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8967366654969600,[2, 1, 11, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5711816693599488,[0, 6, 2, 10, 1, 3, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (2,3) (.branch (1,3) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done) .done))

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,27312,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR14L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨23609688771115008,[1, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12896405119716864,[2, 1, 3, 4, 0, 9, 6]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11103703928209920,[6, 2, 10, 1, 8, 12, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9768612870317056,[6, 2, 10, 1, 11, 5, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8967366654969600,[2, 1, 11, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5711816693599488,[0, 6, 2, 10, 1, 3, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done .done) .done))

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(-12916323731298583,-8610882487532389),(-16998104958570491,-16318180760227671),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,1) (.branch (2,0) .done .done) .done))

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,27312,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(73100456770960552,74279496396298625),(350174768725407793,351943328163414903),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR15L : Box := [(73100456770960552,74279496396298625),(350174768725407793,351943328163414903),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(73100456770960552,74279496396298625),(350174768725407793,351943328163414903),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR15RL : Box := [(73100456770960552,74279496396298625),(350174768725407793,351943328163414903),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(73100456770960552,74279496396298625),(350174768725407793,351943328163414903),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR15RRL : Box := [(73100456770960552,74279496396298625),(350174768725407793,351943328163414903),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]

theorem exactR15RRL : native3View.lookup (768,27317,1,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,27317,1,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(73100456770960552,74279496396298625),(350174768725407793,351943328163414903),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]

theorem exactR15RRR : native3View.lookup (768,27317,2,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,27317,2,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 7 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,27317,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B215
