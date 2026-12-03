import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B169
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(-12916323731298583,-10763603109415486),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-12916323731298583,-10763603109415486),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-12916323731298583,-10763603109415486),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR00LLL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 0]⟩,.terminal⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-11839963420357035,-10763603109415486),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

theorem exactR00LLR : native3View.lookup (768,26630,2,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26630,2,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 4 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-12916323731298583,-10763603109415486),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR00LRL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-11839963420357035,-10763603109415486),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR00LRR : native3View.lookup (768,26630,3,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26630,3,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 4 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-12916323731298583,-10763603109415486),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-12916323731298583,-10763603109415486),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-12916323731298583,-10763603109415486),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR00RRL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-11839963420357035,-10763603109415486),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR00RRR : native3View.lookup (768,26630,4,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26630,4,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 4 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,26630,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR01L : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR01RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,26631,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,3537118876014220),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR02RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 4 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,26631,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03LRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR03LRL : native3View.lookup (768,26631,0,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26631,0,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 4 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,26631,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR04L : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR04RL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR04RRL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

theorem exactR04RRL : native3View.lookup (768,26632,0,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26632,0,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 4 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,26632,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,3537118876014220),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05RRL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR05RRL : native3View.lookup (768,26632,1,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26632,1,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R05 : hybridView.lookup (768,26632,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR06LRL : native3View.lookup (768,26632,2,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26632,2,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 4 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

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

theorem source_R06 : hybridView.lookup (768,26632,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 10, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

theorem exactR07LLR : native3View.lookup (768,26644,0,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26644,0,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 8, 4, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 4 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07RLL : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 12, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR07RLR : native3View.lookup (768,26644,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26644,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07RRL : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR07RRR : native3View.lookup (768,26644,2,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26644,2,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 4 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,26644,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 4, 0]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR08LRL : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

theorem exactR08LRR : native3View.lookup (768,26644,3,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26644,3,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 8 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08RLL : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR08RLL : native3View.lookup (768,26644,4,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26644,4,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR08RLR : native3View.lookup (768,26644,5,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26644,5,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08RRL : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,3) (.branch (0,1) (.branch (0,3) .done (.branch (2,1) .done (.branch (2,3) .done .done))) .done) .done))

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR08RRR : native3View.lookup (768,26644,6,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26644,6,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 8 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 4 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,26644,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 10, 1, 8, 12, 4, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR09LRL : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 10, 1, 8, 4, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

theorem exactR09LRR : native3View.lookup (768,26653,0,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26653,0,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 8 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 4 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 12, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09RRL : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR09RRR : native3View.lookup (768,26653,1,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26653,1,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 4 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,26653,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 4, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR10LRL : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 4, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

theorem exactR10LRR : native3View.lookup (768,26653,3,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26653,3,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 8 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR10RLR : native3View.lookup (768,26653,4,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26653,4,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 8 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR10RRL : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR10RRL : native3View.lookup (768,26653,5,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26653,5,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR10RRR : native3View.lookup (768,26653,6,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26653,6,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 8 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 4 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,26653,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11RRL : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR11RRL : native3View.lookup (768,26653,7,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26653,7,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 4 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,26653,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

theorem exactR12LLL : native3View.lookup (768,26665,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26665,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 4 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,1) .done .done))

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR12RRR : native3View.lookup (768,26665,1,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26665,1,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 8 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 4 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,26665,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR13RLL : native3View.lookup (768,26665,2,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26665,2,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR13RLR : native3View.lookup (768,26665,3,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26665,3,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR13RRL : native3View.lookup (768,26665,4,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26665,4,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR13RRR : native3View.lookup (768,26665,5,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26665,5,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 4 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,26665,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-16998104958570491,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR14L : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-16998104958570491,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-16998104958570491,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR14RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-16998104958570491,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR14RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

theorem exactR14RLL : native3View.lookup (768,26667,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26667,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

theorem exactR14RLR : native3View.lookup (768,26667,1,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26667,1,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-16998104958570491,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR14RRL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4]⟩,(.rotate 1 .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,26667,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-16998104958570491,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-16998104958570491,-16318180760227671),(-12916323731298583,-10763603109415486),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-16998104958570491,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-16998104958570491,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-16998104958570491,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR15RLR : native3View.lookup (768,26667,2,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26667,2,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-16998104958570491,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR15RRL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(0,3537118876014220),(-16998104958570491,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR15RRR : native3View.lookup (768,26667,3,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26667,3,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 2 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,26667,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B169
