import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0371B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(212227132560853208,226375608064910089),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR00L : Box := [(61310060517579817,66026219018932111),(212227132560853208,226375608064910089),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR00LL : Box := [(61310060517579817,66026219018932111),(212227132560853208,226375608064910089),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨13157561210406912,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨6932394380792064,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨3874145133726464,[7, 8, 1, 11, 6, 12, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29568644037067008,[7, 8, 1, 11, 5, 6, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14423118759596800,[8, 1, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3120617337226240,[10, 11, 4, 12, 0, 7, 2, 8]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨981113179112448,[2, 10, 11, 6, 12, 0]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(61310060517579817,66026219018932111),(212227132560853208,226375608064910089),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 5, 6, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,66026219018932111),(212227132560853208,226375608064910089),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨13157561210406912,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨6932394380792064,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨3874145133726464,[7, 8, 1, 11, 6, 12, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29568644037067008,[7, 8, 1, 11, 5, 6, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14423118759596800,[8, 1, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3120617337226240,[10, 11, 4, 12, 0, 7, 2, 8]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨981113179112448,[2, 10, 11, 6, 12, 0]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (371,56,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

def boxR01LL : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

def boxR01LLL : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,2719696793371278),(0,2152720621883097)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

def boxR01LRL : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(0,2152720621883097)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 6 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (371,72,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

def boxR02L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

def boxR02LL : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

def boxR02LLL : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,2719696793371278),(0,2152720621883097)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

theorem exactR02LLR : native3View.lookup (371,72,0,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,72,0,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

def boxR02LRL : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(0,2152720621883097)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

theorem exactR02LRR : native3View.lookup (371,72,1,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,72,1,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 6 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (371,72,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0),(0,2719696793371278),(0,2152720621883097)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0),(0,2719696793371278),(0,2152720621883097)]

def boxR03LL : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,0),(0,2719696793371278),(0,2152720621883097)]

def boxR03LLL : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,2152720621883097)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 11, 5, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0),(0,2719696793371278),(0,2152720621883097)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 6, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,2719696793371278),(0,2152720621883097)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 6, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0),(0,2719696793371278),(0,2152720621883097)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (371,72,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

def boxR04LL : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

def boxR04LLL : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,2719696793371278),(0,2152720621883097)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (371,72,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

def boxR05LL : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

def boxR05LLL : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,2719696793371278),(0,2152720621883097)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

theorem exactR05LLR : native3View.lookup (371,72,2,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,72,2,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (371,72,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(0,3537118876014220),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(0,3537118876014220),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(0,3537118876014220),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (371,151,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(0,3537118876014220),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(0,3537118876014220),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 12]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(0,3537118876014220),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 11, 6, 12]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (371,151,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR08LL : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR08LLL : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR08LRL : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 11, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 6 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (371,173,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR09LL : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR09LLL : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR09LLR : native3View.lookup (371,173,0,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,173,0,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR09LRL : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR09LRR : native3View.lookup (371,173,1,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,173,1,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (371,173,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR10LL : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,0),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR10LLL : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 11, 5, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,0),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) (.branch (1,0) .done .done) .done)) .done)

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (371,173,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR11LL : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR11LLL : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 11, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (371,173,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR12LL : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR12LLL : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR12LLR : native3View.lookup (371,173,2,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,173,2,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (371,173,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(0,2152720621883097)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(0,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(0,2152720621883097)]

def boxR13RL : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(0,2152720621883097)]

def boxR13RRL : Box := [(66026219018932111,70742377520284405),(198078657056796327,205152894808824767),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(0,2152720621883097)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(0,2152720621883097)]

theorem exactR13RRR : native3View.lookup (371,311,0,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,311,0,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 1 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (371,311,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(0,2152720621883097)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0),(0,5439393586742556),(0,2152720621883097)]

def boxR14LL : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (1,0) .done .done))

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(0,2152720621883097)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(0,2152720621883097)]

def boxR14RL : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

def boxR14RLL : Box := [(66026219018932111,70742377520284405),(198078657056796327,205152894808824767),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

theorem exactR14RLL : native3View.lookup (371,311,1,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,311,1,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

theorem exactR14RLR : native3View.lookup (371,311,2,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,311,2,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 1 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(0,2152720621883097)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (371,311,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(0,2152720621883097)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0),(0,5439393586742556),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(0,2152720621883097)]

def boxR15RL : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

def boxR15RLL : Box := [(66026219018932111,70742377520284405),(212227132560853208,219301370312881648),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

theorem exactR15RLL : native3View.lookup (371,311,3,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,311,3,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(66026219018932111,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

theorem exactR15RLR : native3View.lookup (371,311,4,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,311,4,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 1 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(0,2152720621883097)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 6, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (371,311,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0371B000
