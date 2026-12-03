import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP1020B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR00RL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00RRL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit

def boxR00RRR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00RRRL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(0,4305441243766194),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 9, 1, 8, 4, 5]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00RRRL : EfficientHigh.check ruleR00RRRL boxR00RRRL = true := by decide +kernel

theorem areaR00RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRL boxR00RRRL).symm.trans geometryR00RRRL) hit

def boxR00RRRR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 9, 1, 8, 4, 5]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRR : EfficientHigh.check ruleR00RRRR boxR00RRRR = true := by decide +kernel

theorem areaR00RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRR boxR00RRRR).symm.trans geometryR00RRRR) hit

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRR 6 hit with left | right
  · exact areaR00RRRL p w left
  · exact areaR00RRRR p w right

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 2 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (1020,24,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01RL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RRL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit

def boxR01RRR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RRRL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,4305441243766194),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 1, 4, 5]⟩,(.rotate 1 .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR01RRRL : EfficientHigh.check ruleR01RRRL boxR01RRRL = true := by decide +kernel

theorem areaR01RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRL boxR01RRRL).symm.trans geometryR01RRRL) hit

def boxR01RRRR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRR : EfficientHigh.check ruleR01RRRR boxR01RRRR = true := by decide +kernel

theorem areaR01RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRR boxR01RRRR).symm.trans geometryR01RRRR) hit

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRR 6 hit with left | right
  · exact areaR01RRRL p w left
  · exact areaR01RRRR p w right

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (1020,24,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(822864577419879,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(822864577419879,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(822864577419879,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02RL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(822864577419879,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(822864577419879,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RRL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(822864577419879,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit

def boxR02RRR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(822864577419879,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RRRL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(822864577419879,4716873532476133),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 3, 1, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRL : EfficientHigh.check ruleR02RRRL boxR02RRRL = true := by decide +kernel

theorem areaR02RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRL boxR02RRRL).symm.trans geometryR02RRRL) hit

def boxR02RRRR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4716873532476133,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RRRRL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4716873532476133,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR02RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRRL : EfficientHigh.check ruleR02RRRRL boxR02RRRRL = true := by decide +kernel

theorem areaR02RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRL boxR02RRRRL).symm.trans geometryR02RRRRL) hit

def boxR02RRRRR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4716873532476133,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR02RRRRRL : Box := [(0,2358079250676146),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4716873532476133,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR02RRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 3, 1, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) .done .done))

theorem geometryR02RRRRRL : EfficientHigh.check ruleR02RRRRRL boxR02RRRRRL = true := by decide +kernel

theorem areaR02RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRRL boxR02RRRRRL).symm.trans geometryR02RRRRRL) hit

def boxR02RRRRRR : Box := [(2358079250676146,4716158501352293),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4716873532476133,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR02RRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRRRR : EfficientHigh.check ruleR02RRRRRR boxR02RRRRRR = true := by decide +kernel

theorem areaR02RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRRR boxR02RRRRRR).symm.trans geometryR02RRRRRR) hit

theorem areaR02RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRRR 0 hit with left | right
  · exact areaR02RRRRRL p w left
  · exact areaR02RRRRRR p w right

theorem areaR02RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRR 8 hit with left | right
  · exact areaR02RRRRL p w left
  · exact areaR02RRRRR p w right

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRR 6 hit with left | right
  · exact areaR02RRRL p w left
  · exact areaR02RRRR p w right

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 2 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (1020,24,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3015288213041934,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR03L : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3015288213041934,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3015288213041934,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR03RL : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3015288213041934,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3015288213041934,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03RRL : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3015288213041934,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit

def boxR03RRR : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3015288213041934,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03RRRL : Box := [(0,4716158501352293),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3015288213041934,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 9, 1, 8, 4, 5]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRL : EfficientHigh.check ruleR03RRRL boxR03RRRL = true := by decide +kernel

theorem areaR03RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRL boxR03RRRL).symm.trans geometryR03RRRL) hit

def boxR03RRRR : Box := [(0,4716158501352293),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3015288213041934,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03RRRRL : Box := [(0,4716158501352293),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3015288213041934,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR03RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRRL : EfficientHigh.check ruleR03RRRRL boxR03RRRRL = true := by decide +kernel

theorem areaR03RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRL boxR03RRRRL).symm.trans geometryR03RRRRL) hit

def boxR03RRRRR : Box := [(0,4716158501352293),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3015288213041934,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR03RRRRRL : Box := [(0,2358079250676146),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3015288213041934,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR03RRRRRLL : Box := [(0,2358079250676146),(360786125353450453,367860363105478894),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3015288213041934,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR03RRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRRRLL : EfficientHigh.check ruleR03RRRRRLL boxR03RRRRRLL = true := by decide +kernel

theorem areaR03RRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRRLL boxR03RRRRRLL).symm.trans geometryR03RRRRRLL) hit

def boxR03RRRRRLR : Box := [(0,2358079250676146),(360786125353450453,367860363105478894),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3015288213041934,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR03RRRRRLRL : Box := [(0,2358079250676146),(360786125353450453,367860363105478894),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3015288213041934,5813085350287161),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR03RRRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 9, 1, 8, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRRRLRL : EfficientHigh.check ruleR03RRRRRLRL boxR03RRRRRLRL = true := by decide +kernel

theorem areaR03RRRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRRLRL boxR03RRRRRLRL).symm.trans geometryR03RRRRRLRL) hit

def boxR03RRRRRLRR : Box := [(0,2358079250676146),(360786125353450453,367860363105478894),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(5813085350287161,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR03RRRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 9, 1, 8, 4, 5]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRRRLRR : EfficientHigh.check ruleR03RRRRRLRR boxR03RRRRRLRR = true := by decide +kernel

theorem areaR03RRRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRRLRR boxR03RRRRRLRR).symm.trans geometryR03RRRRRLRR) hit

theorem areaR03RRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRRLR 6 hit with left | right
  · exact areaR03RRRRRLRL p w left
  · exact areaR03RRRRRLRR p w right

theorem areaR03RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRRL 2 hit with left | right
  · exact areaR03RRRRRLL p w left
  · exact areaR03RRRRRLR p w right

def boxR03RRRRRR : Box := [(2358079250676146,4716158501352293),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3015288213041934,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR03RRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRRRR : EfficientHigh.check ruleR03RRRRRR boxR03RRRRRR = true := by decide +kernel

theorem areaR03RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRRR boxR03RRRRRR).symm.trans geometryR03RRRRRR) hit

theorem areaR03RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRR 0 hit with left | right
  · exact areaR03RRRRRL p w left
  · exact areaR03RRRRRR p w right

theorem areaR03RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRR 8 hit with left | right
  · exact areaR03RRRRL p w left
  · exact areaR03RRRRR p w right

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRR 1 hit with left | right
  · exact areaR03RRRL p w left
  · exact areaR03RRRR p w right

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (1020,24,6,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3015194538169685,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 3, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,3) .done .done))

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (1020,24,8,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR05L : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR05RL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RRL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit

def boxR05RRR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RRRL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(0,4305441243766194),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 7, 12, 9, 1, 8, 4, 10]⟩,(.cut 3 7 true (.side 12 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done))) .done))

theorem geometryR05RRRL : EfficientHigh.check ruleR05RRRL boxR05RRRL = true := by decide +kernel

theorem areaR05RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRL boxR05RRRL).symm.trans geometryR05RRRL) hit

def boxR05RRRR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 9, 1, 8, 4, 5]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR05RRRR : EfficientHigh.check ruleR05RRRR boxR05RRRR = true := by decide +kernel

theorem areaR05RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRR boxR05RRRR).symm.trans geometryR05RRRR) hit

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRR 6 hit with left | right
  · exact areaR05RRRL p w left
  · exact areaR05RRRR p w right

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 2 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (1020,24,9,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(305741092078868,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR06L : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(305741092078868,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(305741092078868,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR06RL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(305741092078868,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(305741092078868,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RRL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(305741092078868,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit

def boxR06RRR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(305741092078868,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RRRL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(305741092078868,4458311789805628),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 9, 1, 8, 4]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRL : EfficientHigh.check ruleR06RRRL boxR06RRRL = true := by decide +kernel

theorem areaR06RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRL boxR06RRRL).symm.trans geometryR06RRRL) hit

def boxR06RRRR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(4458311789805628,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 8, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,0) .done (.branch (1,0) (.branch (0,3) .done .done) .done))

theorem geometryR06RRRR : EfficientHigh.check ruleR06RRRR boxR06RRRR = true := by decide +kernel

theorem areaR06RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRR boxR06RRRR).symm.trans geometryR06RRRR) hit

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRR 6 hit with left | right
  · exact areaR06RRRL p w left
  · exact areaR06RRRR p w right

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (1020,24,10,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(305586168251687,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR07L : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(305586168251687,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(305586168251687,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR07RL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(305586168251687,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(305586168251687,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RRL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(305586168251687,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit

def boxR07RRR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(305586168251687,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RRRL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(305586168251687,4458234327892037),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 3, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RRRL : EfficientHigh.check ruleR07RRRL boxR07RRRL = true := by decide +kernel

theorem areaR07RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRL boxR07RRRL).symm.trans geometryR07RRRL) hit

def boxR07RRRR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(4458234327892037,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 3, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RRRR : EfficientHigh.check ruleR07RRRR boxR07RRRR = true := by decide +kernel

theorem areaR07RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRR boxR07RRRR).symm.trans geometryR07RRRR) hit

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRR 6 hit with left | right
  · exact areaR07RRRL p w left
  · exact areaR07RRRR p w right

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (1020,24,12,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08L : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08RL : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08RRL : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit

def boxR08RRR : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08RRRL : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(0,4305441243766194),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 9, 1, 8, 4, 10]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR08RRRL : EfficientHigh.check ruleR08RRRL boxR08RRRL = true := by decide +kernel

theorem areaR08RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRL boxR08RRRL).symm.trans geometryR08RRRL) hit

def boxR08RRRR : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08RRRRL : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR08RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRRL : EfficientHigh.check ruleR08RRRRL boxR08RRRRL = true := by decide +kernel

theorem areaR08RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRL boxR08RRRRL).symm.trans geometryR08RRRRL) hit

def boxR08RRRRR : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR08RRRRRL : Box := [(0,2358079250676146),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR08RRRRRLL : Box := [(0,2358079250676146),(353711887601422013,367860363105478894),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR08RRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRRRLL : EfficientHigh.check ruleR08RRRRRLL boxR08RRRRRLL = true := by decide +kernel

theorem areaR08RRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRRLL boxR08RRRRRLL).symm.trans geometryR08RRRRRLL) hit

def boxR08RRRRRLR : Box := [(0,2358079250676146),(353711887601422013,367860363105478894),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR08RRRRRLRL : Box := [(0,2358079250676146),(353711887601422013,360786125353450453),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR08RRRRRLRLL : Box := [(0,2358079250676146),(353711887601422013,360786125353450453),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,-538180155470775)]

def ruleR08RRRRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRRRLRLL : EfficientHigh.check ruleR08RRRRRLRLL boxR08RRRRRLRLL = true := by decide +kernel

theorem areaR08RRRRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRRLRLL boxR08RRRRRLRLL).symm.trans geometryR08RRRRRLRLL) hit

def boxR08RRRRRLRLR : Box := [(0,2358079250676146),(353711887601422013,360786125353450453),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-538180155470775,0)]

def ruleR08RRRRRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 8, 4, 10]⟩,(.rotate 1 .terminal)⟩] (.branch (0,1) .done (.branch (1,0) (.branch (1,1) .done .done) .done))

theorem geometryR08RRRRRLRLR : EfficientHigh.check ruleR08RRRRRLRLR boxR08RRRRRLRLR = true := by decide +kernel

theorem areaR08RRRRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRRLRLR boxR08RRRRRLRLR).symm.trans geometryR08RRRRRLRLR) hit

theorem areaR08RRRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRRRLRL 8 hit with left | right
  · exact areaR08RRRRRLRLL p w left
  · exact areaR08RRRRRLRLR p w right

def boxR08RRRRRLRR : Box := [(0,2358079250676146),(360786125353450453,367860363105478894),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR08RRRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 9, 1, 8, 4]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (0,0) .done .done))

theorem geometryR08RRRRRLRR : EfficientHigh.check ruleR08RRRRRLRR boxR08RRRRRLRR = true := by decide +kernel

theorem areaR08RRRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRRLRR boxR08RRRRRLRR).symm.trans geometryR08RRRRRLRR) hit

theorem areaR08RRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRRRLR 1 hit with left | right
  · exact areaR08RRRRRLRL p w left
  · exact areaR08RRRRRLRR p w right

theorem areaR08RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRRRL 2 hit with left | right
  · exact areaR08RRRRRLL p w left
  · exact areaR08RRRRRLR p w right

def boxR08RRRRRR : Box := [(2358079250676146,4716158501352293),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR08RRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRRRR : EfficientHigh.check ruleR08RRRRRR boxR08RRRRRR = true := by decide +kernel

theorem areaR08RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRRR boxR08RRRRRR).symm.trans geometryR08RRRRRR) hit

theorem areaR08RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRRR 0 hit with left | right
  · exact areaR08RRRRRL p w left
  · exact areaR08RRRRRR p w right

theorem areaR08RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRR 8 hit with left | right
  · exact areaR08RRRRL p w left
  · exact areaR08RRRRR p w right

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRR 6 hit with left | right
  · exact areaR08RRRL p w left
  · exact areaR08RRRR p w right

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (1020,24,13,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8334352823500556),(0,5439393586742556),(5449476605876283,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 9, 1, 4, 5]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (1020,47,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(0,5439393586742556),(1455278051493754,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 3, 1, 4, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (1,1) .done .done) .done))

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (1020,47,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8234528556176053),(0,5439393586742556),(5449390857339378,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 3, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (1020,47,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8335529524011195),(10878787173485113,16318180760227669),(5439635700258524,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 1, 8]⟩,.terminal⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (1020,47,17,0) = some boxR12 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP1020B000
