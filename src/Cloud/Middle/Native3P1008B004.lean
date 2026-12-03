import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P1008B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨26524861855471104,[0, 2, 12, 1, 3, 4, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4984122896915456,[2, 12, 1, 8, 4, 10, 0]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨21511730077293824,[0, 2, 12, 1, 3, 5, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19036879208247552,[8, 10, 0, 6, 2, 7, 12, 1]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR00LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR00LRL : native3View.lookup (1008,1479,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(1008,1479,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨26524861855471104,[0, 2, 12, 1, 3, 4, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4984122896915456,[2, 12, 1, 8, 4, 10, 0]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨21511730077293824,[0, 2, 12, 1, 3, 5, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19036879208247552,[8, 10, 0, 6, 2, 7, 12, 1]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(219301370312881648,222838489188895868),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨26524861855471104,[0, 2, 12, 1, 3, 4, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4984122896915456,[2, 12, 1, 8, 4, 10, 0]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨21511730077293824,[0, 2, 12, 1, 3, 5, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19036879208247552,[8, 10, 0, 6, 2, 7, 12, 1]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (1008,1479,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 9, 1, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR01RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 1, 10]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR01RLR : native3View.lookup (1008,1635,0,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(1008,1635,0,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(219301370312881648,222838489188895868),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 9, 1, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (1008,1635,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR02L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 10]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR02RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR02RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

theorem exactR02RLL : native3View.lookup (1008,1652,1,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(1008,1652,1,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

theorem exactR02RLR : native3View.lookup (1008,1652,2,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(1008,1652,2,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 9, 1, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (1008,1652,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,224607048626902978),(16318180760227669,21757574346970226),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,224607048626902978),(16318180760227669,21757574346970226),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 1, 10]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,224607048626902978),(16318180760227669,21757574346970226),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR03RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(16318180760227669,21757574346970226),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR03RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

theorem exactR03RLL : native3View.lookup (1008,1652,3,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(1008,1652,3,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(19037877553598947,21757574346970226),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 1, 10]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 3 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(222838489188895868,224607048626902978),(16318180760227669,21757574346970226),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 1, 8, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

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

theorem source_R03 : hybridView.lookup (1008,1652,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR04RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR04RLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

theorem exactR04RLL : native3View.lookup (1008,1658,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(1008,1658,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

theorem exactR04RLR : native3View.lookup (1008,1658,1,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(1008,1658,1,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 9, 1, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (1008,1658,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,224607048626902978),(16318180760227669,21757574346970226),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,224607048626902978),(16318180760227669,21757574346970226),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 1, 10]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,224607048626902978),(16318180760227669,21757574346970226),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR05RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(16318180760227669,21757574346970226),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR05RLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

theorem exactR05RLL : native3View.lookup (1008,1658,2,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(1008,1658,2,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(19037877553598947,21757574346970226),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 1, 10]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 3 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,224607048626902978),(16318180760227669,21757574346970226),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 1, 8, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (1008,1658,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR06RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR06RLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR06RLL : native3View.lookup (1008,1691,0,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(1008,1691,0,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR06RLR : native3View.lookup (1008,1691,1,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(1008,1691,1,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 8, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (1008,1691,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,224607048626902978),(16318180760227669,21757574346970226),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,224607048626902978),(16318180760227669,21757574346970226),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 1, 10]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,224607048626902978),(16318180760227669,21757574346970226),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR07RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(16318180760227669,21757574346970226),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR07RLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR07RLL : native3View.lookup (1008,1691,2,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(1008,1691,2,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 1, 10]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 3 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,224607048626902978),(16318180760227669,21757574346970226),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 1, 8, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (1008,1691,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2039772595028458,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR08L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2039772595028458,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 9, 1, 3, 4, 10]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2039772595028458,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 9, 1, 3, 5, 10]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (1008,1739,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2039772595028458,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR09L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2039772595028458,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 9, 1, 3, 4, 10]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2039772595028458,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 9, 1, 3, 5, 10]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (1008,1739,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 1, 3, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR10LLR : native3View.lookup (1008,1804,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(1008,1804,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 8, 4, 10]⟩,(.rotate 3 .terminal)⟩] (.branch (1,3) (.branch (1,0) .done (.branch (2,3) .done (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done (.branch (2,0) (.branch (0,0) .done .done) .done))) .done))) .done)

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR10LRR : native3View.lookup (1008,1804,1,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(1008,1804,1,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 8, 5, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (1008,1804,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 3, 8, 4, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (1,3) (.branch (2,3) .done (.branch (0,3) .done (.branch (2,0) .done .done))) .done) .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 8, 5, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (1008,1804,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR12L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 3, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 3, 8, 5, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (1008,1811,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,224607048626902978),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 1, 3, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,224607048626902978),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,224607048626902978),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 1, 3, 8, 4, 10]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,224607048626902978),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,224607048626902978),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR13RRL : native3View.lookup (1008,1831,0,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(1008,1831,0,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,224607048626902978),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 1, 3, 8, 5, 10]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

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

theorem source_R13 : hybridView.lookup (1008,1831,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(224607048626902978,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR14LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR14LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 3, 8, 5, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 5, 10]⟩,.terminal⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (1,1) .done (.branch (2,1) .done .done)) .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (1008,1918,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(224607048626902978,226375608064910089),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR15L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 3, 8, 5, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) (.branch (2,0) (.branch (2,3) .done (.branch (1,3) .done .done)) .done) .done)) .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR15RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR15RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 8, 10]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 5, 10]⟩,.terminal⟩] .done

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

theorem source_R15 : hybridView.lookup (1008,1941,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P1008B004
