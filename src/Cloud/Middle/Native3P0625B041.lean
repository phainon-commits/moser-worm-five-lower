import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0625B041
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(0,10878787173485113),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00RL : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00RLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR00RLL : native3View.lookup (625,2294,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2294,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(66026219018932111,70742377520284405),(318340698841279812,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR00RLR : native3View.lookup (625,2294,1,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2294,1,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 1 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (625,2294,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(0,10878787173485113),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 12]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR01RL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR01RRL : Box := [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR01RRL : native3View.lookup (625,2294,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2294,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR01RRR : native3View.lookup (625,2294,3,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2294,3,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 1 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (625,2294,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR02LL : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR02LLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 8, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(66026219018932111,70742377520284405),(318340698841279812,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 12]⟩,.terminal⟩] (.branch (1,0) (.branch (0,0) .done .done) .done)

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 1 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 8, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 8, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (625,2306,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR03LL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (625,2306,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR04LL : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR04LLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR04LLL : native3View.lookup (625,2311,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2311,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨45648333363438592,[12, 0, 9, 2, 7, 3, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13118251671907840,[11, 12, 0, 9, 2, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13291009002581504,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(66026219018932111,70742377520284405),(318340698841279812,325414936593308252),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨45648333363438592,[12, 0, 9, 2, 7, 3, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13118251671907840,[11, 12, 0, 9, 2, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13291009002581504,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨45648333363438592,[12, 0, 9, 2, 7, 3, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13118251671907840,[11, 12, 0, 9, 2, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13291009002581504,[0, 2, 1, 5]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,0) (.branch (0,3) .done .done) .done))

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (625,2311,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR05LL : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR05LLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 8, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(66026219018932111,70742377520284405),(318340698841279812,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 12]⟩,.terminal⟩] (.branch (1,0) (.branch (0,0) .done .done) .done)

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 1 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 8, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 8, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (625,2322,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR06LL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (625,2322,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(0,10878787173485113),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR07L : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR07RL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR07RLL : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR07RLL : native3View.lookup (625,2334,0,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2334,0,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR07RLR : native3View.lookup (625,2334,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2334,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 1 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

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

theorem source_R07 : hybridView.lookup (625,2334,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(0,10878787173485113),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR08L : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR08LL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR08RL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR08RRL : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR08RRL : native3View.lookup (625,2334,2,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2334,2,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR08RRR : native3View.lookup (625,2334,3,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2334,3,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 1 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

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

theorem source_R08 : hybridView.lookup (625,2334,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR09L : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR09LL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR09LLL : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR09LLL : native3View.lookup (625,2350,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2350,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR09LLR : native3View.lookup (625,2350,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2350,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 1 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 5, 12]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 8, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (625,2350,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(0,3537118876014220),(16318180760227669,21757574346970226),(-12916323731298583,-10763603109415486),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR10L : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(0,3537118876014220),(16318180760227669,21757574346970226),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR10LL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(0,3537118876014220),(16318180760227669,21757574346970226),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR10LLL : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(0,3537118876014220),(16318180760227669,21757574346970226),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR10LLL : native3View.lookup (625,2350,2,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2350,2,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(16318180760227669,21757574346970226),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR10LLR : native3View.lookup (625,2350,3,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2350,3,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 1 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(0,3537118876014220),(16318180760227669,21757574346970226),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(0,3537118876014220),(16318180760227669,21757574346970226),(-12916323731298583,-10763603109415486),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 8, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (1,1) .done .done) .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (625,2350,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR11L : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR11LL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR11LRL : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 11, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR11LRR : native3View.lookup (625,2350,4,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2350,4,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 1 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (625,2350,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR12LLL : native3View.lookup (625,2366,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2366,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,3537118876014220),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 3 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12LRL : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,3537118876014220),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 3 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RLL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR12RLL : native3View.lookup (625,2366,1,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2366,1,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,3537118876014220),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 3, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,0) .done .done))

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 3 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR12RRL : native3View.lookup (625,2366,2,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2366,2,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,3537118876014220),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR12RRR : native3View.lookup (625,2366,3,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2366,3,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 3 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (625,2366,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR13LLL : native3View.lookup (625,2366,4,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2366,4,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR13LLR : native3View.lookup (625,2366,5,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2366,5,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR13RLL : native3View.lookup (625,2366,6,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2366,6,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR13RLR : native3View.lookup (625,2366,7,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2366,7,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR13RRL : native3View.lookup (625,2366,8,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2366,8,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR13RRR : native3View.lookup (625,2366,9,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2366,9,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 1 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (625,2366,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14RLL : native3View.lookup (625,2366,10,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2366,10,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 3, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 3 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,3) .done .done) .done)

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 3 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (625,2366,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR15RLR : native3View.lookup (625,2366,11,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2366,11,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15RRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR15RRL : native3View.lookup (625,2366,12,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2366,12,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR15RRR : native3View.lookup (625,2366,13,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2366,13,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 5 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (625,2366,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0625B041
