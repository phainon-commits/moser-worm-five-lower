import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0508B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR00RL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00RRL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit

def boxR00RRR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00RRRL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(0,5439393586742556),(0,4305441243766194),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 9, 1, 4, 7, 10]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR00RRRL : EfficientHigh.check ruleR00RRRL boxR00RRRL = true := by decide +kernel

theorem areaR00RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRL boxR00RRRL).symm.trans geometryR00RRRL) hit

def boxR00RRRR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 9, 1, 4, 7]⟩,(.cut 3 7 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,1) .done .done))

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

theorem source_R00 : stationaryView.lookup (508,22,6,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01RL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RRL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit

def boxR01RRR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RRRL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,4305441243766194),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RRRLL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,4305441243766194),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR01RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRLL : EfficientHigh.check ruleR01RRRLL boxR01RRRLL = true := by decide +kernel

theorem areaR01RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLL boxR01RRRLL).symm.trans geometryR01RRRLL) hit

def boxR01RRRLR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,4305441243766194),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR01RRRLRL : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,4305441243766194),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR01RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4, 10]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done (.branch (1,3) (.branch (0,1) (.branch (0,0) (.branch (2,3) .done (.branch (2,0) .done (.branch (1,0) .done (.branch (2,1) .done .done)))) .done) .done) .done))

theorem geometryR01RRRLRL : EfficientHigh.check ruleR01RRRLRL boxR01RRRLRL = true := by decide +kernel

theorem areaR01RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRL boxR01RRRLRL).symm.trans geometryR01RRRLRL) hit

def boxR01RRRLRR : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,4305441243766194),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR01RRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRLRR : EfficientHigh.check ruleR01RRRLRR boxR01RRRLRR = true := by decide +kernel

theorem areaR01RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRR boxR01RRRLRR).symm.trans geometryR01RRRLRR) hit

theorem areaR01RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLR 0 hit with left | right
  · exact areaR01RRRLRL p w left
  · exact areaR01RRRLRR p w right

theorem areaR01RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRL 8 hit with left | right
  · exact areaR01RRRLL p w left
  · exact areaR01RRRLR p w right

def boxR01RRRR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RRRRL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR01RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRRL : EfficientHigh.check ruleR01RRRRL boxR01RRRRL = true := by decide +kernel

theorem areaR01RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRL boxR01RRRRL).symm.trans geometryR01RRRRL) hit

def boxR01RRRRR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR01RRRRRL : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR01RRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (1,1) .done (.branch (1,3) .done .done)) .done))

theorem geometryR01RRRRRL : EfficientHigh.check ruleR01RRRRRL boxR01RRRRRL = true := by decide +kernel

theorem areaR01RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRRL boxR01RRRRRL).symm.trans geometryR01RRRRRL) hit

def boxR01RRRRRR : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR01RRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRRRR : EfficientHigh.check ruleR01RRRRRR boxR01RRRRRR = true := by decide +kernel

theorem areaR01RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRRR boxR01RRRRRR).symm.trans geometryR01RRRRRR) hit

theorem areaR01RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRRR 0 hit with left | right
  · exact areaR01RRRRRL p w left
  · exact areaR01RRRRRR p w right

theorem areaR01RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRR 8 hit with left | right
  · exact areaR01RRRRL p w left
  · exact areaR01RRRRR p w right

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

theorem source_R01 : stationaryView.lookup (508,22,9,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 9, 1, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (1,1) .done .done) .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (508,22,15,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,7895370034286155),(16318180760227669,21757574346970226),(940327102612986,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR03L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(4305441243766194,7895370034286155),(16318180760227669,21757574346970226),(940327102612986,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,7895370034286155),(16318180760227669,21757574346970226),(940327102612986,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR03RL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,7895370034286155),(16318180760227669,21757574346970226),(940327102612986,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,7895370034286155),(16318180760227669,21757574346970226),(940327102612986,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03RRL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(4305441243766194,7895370034286155),(16318180760227669,21757574346970226),(940327102612986,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit

def boxR03RRR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,7895370034286155),(16318180760227669,21757574346970226),(940327102612986,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03RRRL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,7895370034286155),(16318180760227669,21757574346970226),(940327102612986,4775604795072687),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 9, 1, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRL : EfficientHigh.check ruleR03RRRL boxR03RRRL = true := by decide +kernel

theorem areaR03RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRL boxR03RRRL).symm.trans geometryR03RRRL) hit

def boxR03RRRR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,7895370034286155),(16318180760227669,21757574346970226),(4775604795072687,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 9, 1, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (1,3) .done .done) .done)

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

theorem source_R03 : stationaryView.lookup (508,22,16,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04RL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RRL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit

def boxR04RRR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RRRL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,4305441243766194),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RRRLL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,4305441243766194),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR04RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRLL : EfficientHigh.check ruleR04RRRLL boxR04RRRLL = true := by decide +kernel

theorem areaR04RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLL boxR04RRRLL).symm.trans geometryR04RRRLL) hit

def boxR04RRRLR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,4305441243766194),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR04RRRLRL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,4305441243766194),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR04RRRLRLL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(222838489188895868,224607048626902978),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,4305441243766194),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR04RRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRLRLL : EfficientHigh.check ruleR04RRRLRLL boxR04RRRLRLL = true := by decide +kernel

theorem areaR04RRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLRLL boxR04RRRLRLL).symm.trans geometryR04RRRLRLL) hit

def boxR04RRRLRLR : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(224607048626902978,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,4305441243766194),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR04RRRLRLRL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,4305441243766194),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR04RRRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 6, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRLRLRL : EfficientHigh.check ruleR04RRRLRLRL boxR04RRRLRLRL = true := by decide +kernel

theorem areaR04RRRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLRLRL boxR04RRRLRLRL).symm.trans geometryR04RRRLRLRL) hit

def boxR04RRRLRLRR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,4305441243766194),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR04RRRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6, 4, 10]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR04RRRLRLRR : EfficientHigh.check ruleR04RRRLRLRR boxR04RRRLRLRR = true := by decide +kernel

theorem areaR04RRRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLRLRR boxR04RRRLRLRR).symm.trans geometryR04RRRLRLRR) hit

theorem areaR04RRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLRLR 1 hit with left | right
  · exact areaR04RRRLRLRL p w left
  · exact areaR04RRRLRLRR p w right

theorem areaR04RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLRL 2 hit with left | right
  · exact areaR04RRRLRLL p w left
  · exact areaR04RRRLRLR p w right

def boxR04RRRLRR : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,4305441243766194),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR04RRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRLRR : EfficientHigh.check ruleR04RRRLRR boxR04RRRLRR = true := by decide +kernel

theorem areaR04RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLRR boxR04RRRLRR).symm.trans geometryR04RRRLRR) hit

theorem areaR04RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLR 0 hit with left | right
  · exact areaR04RRRLRL p w left
  · exact areaR04RRRLRR p w right

theorem areaR04RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRL 8 hit with left | right
  · exact areaR04RRRLL p w left
  · exact areaR04RRRLR p w right

def boxR04RRRR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04RRRR : EfficientHigh.check ruleR04RRRR boxR04RRRR = true := by decide +kernel

theorem areaR04RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRR boxR04RRRR).symm.trans geometryR04RRRR) hit

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRR 6 hit with left | right
  · exact areaR04RRRL p w left
  · exact areaR04RRRR p w right

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (508,22,19,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR05L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 5, 1, 6, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (1,1) (.branch (2,1) .done (.branch (0,0) .done .done)) .done) .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (508,22,23,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR06L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR06RL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RRL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit

def boxR06RRR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RRRL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,4305441243766194),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6, 4, 10]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done (.branch (1,3) (.branch (0,1) .done .done) .done))

theorem geometryR06RRRL : EfficientHigh.check ruleR06RRRL boxR06RRRL = true := by decide +kernel

theorem areaR06RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRL boxR06RRRL).symm.trans geometryR06RRRL) hit

def boxR06RRRR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RRRRL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR06RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRRL : EfficientHigh.check ruleR06RRRRL boxR06RRRRL = true := by decide +kernel

theorem areaR06RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRL boxR06RRRRL).symm.trans geometryR06RRRRL) hit

def boxR06RRRRR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR06RRRRRL : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR06RRRRRLL : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(222838489188895868,224607048626902978),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR06RRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRRRLL : EfficientHigh.check ruleR06RRRRRLL boxR06RRRRRLL = true := by decide +kernel

theorem areaR06RRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRRLL boxR06RRRRRLL).symm.trans geometryR06RRRRRLL) hit

def boxR06RRRRRLR : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(224607048626902978,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR06RRRRRLRL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(224607048626902978,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR06RRRRRLRLL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(224607048626902978,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,-538180155470775)]

def ruleR06RRRRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRRRLRLL : EfficientHigh.check ruleR06RRRRRLRLL boxR06RRRRRLRLL = true := by decide +kernel

theorem areaR06RRRRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRRLRLL boxR06RRRRRLRLL).symm.trans geometryR06RRRRRLRLL) hit

def boxR06RRRRRLRLR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(224607048626902978,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-538180155470775,0)]

def boxR06RRRRRLRLRL : Box := [(0,1179039625338073),(127336279536511924,134410517288540364),(224607048626902978,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-538180155470775,0)]

def boxR06RRRRRLRLRLL : Box := [(0,1179039625338073),(127336279536511924,134410517288540364),(224607048626902978,225491328345906533),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-538180155470775,0)]

def ruleR06RRRRRLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRRRLRLRLL : EfficientHigh.check ruleR06RRRRRLRLRLL boxR06RRRRRLRLRLL = true := by decide +kernel

theorem areaR06RRRRRLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRRLRLRLL boxR06RRRRRLRLRLL).symm.trans geometryR06RRRRRLRLRLL) hit

def boxR06RRRRRLRLRLR : Box := [(0,1179039625338073),(127336279536511924,134410517288540364),(225491328345906533,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-538180155470775,0)]

def boxR06RRRRRLRLRLRL : Box := [(0,1179039625338073),(127336279536511924,134410517288540364),(225491328345906533,226375608064910089),(16318180760227669,19037877553598947),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-538180155470775,0)]

def ruleR06RRRRRLRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RRRRRLRLRLRL : EfficientHigh.check ruleR06RRRRRLRLRLRL boxR06RRRRRLRLRLRL = true := by decide +kernel

theorem areaR06RRRRRLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRRLRLRLRL boxR06RRRRRLRLRLRL).symm.trans geometryR06RRRRRLRLRLRL) hit

def boxR06RRRRRLRLRLRR : Box := [(0,1179039625338073),(127336279536511924,134410517288540364),(225491328345906533,226375608064910089),(19037877553598947,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-538180155470775,0)]

def boxR06RRRRRLRLRLRRL : Box := [(0,1179039625338073),(127336279536511924,134410517288540364),(225491328345906533,226375608064910089),(19037877553598947,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(-538180155470775,0)]

def ruleR06RRRRRLRLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 10]⟩,.terminal⟩] .done

theorem geometryR06RRRRRLRLRLRRL : EfficientHigh.check ruleR06RRRRRLRLRLRRL boxR06RRRRRLRLRLRRL = true := by decide +kernel

theorem areaR06RRRRRLRLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRLRLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRRLRLRLRRL boxR06RRRRRLRLRLRRL).symm.trans geometryR06RRRRRLRLRLRRL) hit

def boxR06RRRRRLRLRLRRR : Box := [(0,1179039625338073),(127336279536511924,134410517288540364),(225491328345906533,226375608064910089),(19037877553598947,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-538180155470775,0)]

def ruleR06RRRRRLRLRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 9, 6, 4, 10]⟩,(.rotate 1 .terminal)⟩] (.branch (0,1) .done (.branch (1,0) (.branch (1,1) .done .done) .done))

theorem geometryR06RRRRRLRLRLRRR : EfficientHigh.check ruleR06RRRRRLRLRLRRR boxR06RRRRRLRLRLRRR = true := by decide +kernel

theorem areaR06RRRRRLRLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRLRLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRRLRLRLRRR boxR06RRRRRLRLRLRRR).symm.trans geometryR06RRRRRLRLRLRRR) hit

theorem areaR06RRRRRLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRLRLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRRLRLRLRR 7 hit with left | right
  · exact areaR06RRRRRLRLRLRRL p w left
  · exact areaR06RRRRRLRLRLRRR p w right

theorem areaR06RRRRRLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRRLRLRLR 3 hit with left | right
  · exact areaR06RRRRRLRLRLRL p w left
  · exact areaR06RRRRRLRLRLRR p w right

theorem areaR06RRRRRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRRLRLRL 2 hit with left | right
  · exact areaR06RRRRRLRLRLL p w left
  · exact areaR06RRRRRLRLRLR p w right

def boxR06RRRRRLRLRR : Box := [(1179039625338073,2358079250676146),(127336279536511924,134410517288540364),(224607048626902978,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-538180155470775,0)]

def ruleR06RRRRRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRRRLRLRR : EfficientHigh.check ruleR06RRRRRLRLRR boxR06RRRRRLRLRR = true := by decide +kernel

theorem areaR06RRRRRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRRLRLRR boxR06RRRRRLRLRR).symm.trans geometryR06RRRRRLRLRR) hit

theorem areaR06RRRRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRRLRLR 0 hit with left | right
  · exact areaR06RRRRRLRLRL p w left
  · exact areaR06RRRRRLRLRR p w right

theorem areaR06RRRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRRLRL 8 hit with left | right
  · exact areaR06RRRRRLRLL p w left
  · exact areaR06RRRRRLRLR p w right

def boxR06RRRRRLRR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(224607048626902978,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR06RRRRRLRRL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(224607048626902978,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,-538180155470775)]

def ruleR06RRRRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRRRLRRL : EfficientHigh.check ruleR06RRRRRLRRL boxR06RRRRRLRRL = true := by decide +kernel

theorem areaR06RRRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRRLRRL boxR06RRRRRLRRL).symm.trans geometryR06RRRRRLRRL) hit

def boxR06RRRRRLRRR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(224607048626902978,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-538180155470775,0)]

def boxR06RRRRRLRRRL : Box := [(0,1179039625338073),(134410517288540364,141484755040568805),(224607048626902978,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-538180155470775,0)]

def ruleR06RRRRRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 6, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRRRLRRRL : EfficientHigh.check ruleR06RRRRRLRRRL boxR06RRRRRLRRRL = true := by decide +kernel

theorem areaR06RRRRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRRLRRRL boxR06RRRRRLRRRL).symm.trans geometryR06RRRRRLRRRL) hit

def boxR06RRRRRLRRRR : Box := [(1179039625338073,2358079250676146),(134410517288540364,141484755040568805),(224607048626902978,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-538180155470775,0)]

def ruleR06RRRRRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRRRLRRRR : EfficientHigh.check ruleR06RRRRRLRRRR boxR06RRRRRLRRRR = true := by decide +kernel

theorem areaR06RRRRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRRLRRRR boxR06RRRRRLRRRR).symm.trans geometryR06RRRRRLRRRR) hit

theorem areaR06RRRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRRLRRR 0 hit with left | right
  · exact areaR06RRRRRLRRRL p w left
  · exact areaR06RRRRRLRRRR p w right

theorem areaR06RRRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRRLRR 8 hit with left | right
  · exact areaR06RRRRRLRRL p w left
  · exact areaR06RRRRRLRRR p w right

theorem areaR06RRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRRLR 1 hit with left | right
  · exact areaR06RRRRRLRL p w left
  · exact areaR06RRRRRLRR p w right

theorem areaR06RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRRL 2 hit with left | right
  · exact areaR06RRRRRLL p w left
  · exact areaR06RRRRRLR p w right

def boxR06RRRRRR : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR06RRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRRRR : EfficientHigh.check ruleR06RRRRRR boxR06RRRRRR = true := by decide +kernel

theorem areaR06RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRRR boxR06RRRRRR).symm.trans geometryR06RRRRRR) hit

theorem areaR06RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRR 0 hit with left | right
  · exact areaR06RRRRRL p w left
  · exact areaR06RRRRRR p w right

theorem areaR06RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRR 8 hit with left | right
  · exact areaR06RRRRL p w left
  · exact areaR06RRRRR p w right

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

theorem source_R06 : stationaryView.lookup (508,22,26,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,7786715108812304),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR07L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(0,7786715108812304),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,7786715108812304),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR07RL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,7786715108812304),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,7786715108812304),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RRL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(0,7786715108812304),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit

def boxR07RRR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,7786715108812304),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RRRL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,3893357554406152),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 5, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RRRL : EfficientHigh.check ruleR07RRRL boxR07RRRL = true := by decide +kernel

theorem areaR07RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRL boxR07RRRL).symm.trans geometryR07RRRL) hit

def boxR07RRRR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(3893357554406152,7786715108812304),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RRRRL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(3893357554406152,7786715108812304),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR07RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07RRRRL : EfficientHigh.check ruleR07RRRRL boxR07RRRRL = true := by decide +kernel

theorem areaR07RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRRL boxR07RRRRL).symm.trans geometryR07RRRRL) hit

def boxR07RRRRR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(3893357554406152,7786715108812304),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR07RRRRRL : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(3893357554406152,7786715108812304),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR07RRRRRLL : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(222838489188895868,224607048626902978),(16318180760227669,21757574346970226),(3893357554406152,7786715108812304),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR07RRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07RRRRRLL : EfficientHigh.check ruleR07RRRRRLL boxR07RRRRRLL = true := by decide +kernel

theorem areaR07RRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRRRLL boxR07RRRRRLL).symm.trans geometryR07RRRRRLL) hit

def boxR07RRRRRLR : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(224607048626902978,226375608064910089),(16318180760227669,21757574346970226),(3893357554406152,7786715108812304),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR07RRRRRLRL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(224607048626902978,226375608064910089),(16318180760227669,21757574346970226),(3893357554406152,7786715108812304),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR07RRRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RRRRRLRL : EfficientHigh.check ruleR07RRRRRLRL boxR07RRRRRLRL = true := by decide +kernel

theorem areaR07RRRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRRRLRL boxR07RRRRRLRL).symm.trans geometryR07RRRRRLRL) hit

def boxR07RRRRRLRR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(224607048626902978,226375608064910089),(16318180760227669,21757574346970226),(3893357554406152,7786715108812304),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR07RRRRRLRRL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(224607048626902978,226375608064910089),(16318180760227669,21757574346970226),(3893357554406152,7786715108812304),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-1076360310941549,-538180155470775)]

def ruleR07RRRRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07RRRRRLRRL : EfficientHigh.check ruleR07RRRRRLRRL boxR07RRRRRLRRL = true := by decide +kernel

theorem areaR07RRRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRRRLRRL boxR07RRRRRLRRL).symm.trans geometryR07RRRRRLRRL) hit

def boxR07RRRRRLRRR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(224607048626902978,226375608064910089),(16318180760227669,21757574346970226),(3893357554406152,7786715108812304),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-538180155470775,0)]

def ruleR07RRRRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 6, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RRRRRLRRR : EfficientHigh.check ruleR07RRRRRLRRR boxR07RRRRRLRRR = true := by decide +kernel

theorem areaR07RRRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRRRLRRR boxR07RRRRRLRRR).symm.trans geometryR07RRRRRLRRR) hit

theorem areaR07RRRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRRRRLRR 8 hit with left | right
  · exact areaR07RRRRRLRRL p w left
  · exact areaR07RRRRRLRRR p w right

theorem areaR07RRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRRRRLR 1 hit with left | right
  · exact areaR07RRRRRLRL p w left
  · exact areaR07RRRRRLRR p w right

theorem areaR07RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRRRRL 2 hit with left | right
  · exact areaR07RRRRRLL p w left
  · exact areaR07RRRRRLR p w right

def boxR07RRRRRR : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(3893357554406152,7786715108812304),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR07RRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07RRRRRR : EfficientHigh.check ruleR07RRRRRR boxR07RRRRRR = true := by decide +kernel

theorem areaR07RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRRRR boxR07RRRRRR).symm.trans geometryR07RRRRRR) hit

theorem areaR07RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRRRR 0 hit with left | right
  · exact areaR07RRRRRL p w left
  · exact areaR07RRRRRR p w right

theorem areaR07RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRRR 8 hit with left | right
  · exact areaR07RRRRL p w left
  · exact areaR07RRRRR p w right

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRR 4 hit with left | right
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

theorem source_R07 : stationaryView.lookup (508,22,30,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(1476531438855240,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08L : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(1476531438855240,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(1476531438855240,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08RL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(1476531438855240,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(1476531438855240,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08RRL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(1476531438855240,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit

def boxR08RRR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(1476531438855240,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08RRRL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(1476531438855240,5043706963193814),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RRRL : EfficientHigh.check ruleR08RRRL boxR08RRRL = true := by decide +kernel

theorem areaR08RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRL boxR08RRRL).symm.trans geometryR08RRRL) hit

def boxR08RRRR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(5043706963193814,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 1, 6, 4, 7, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08RRRR : EfficientHigh.check ruleR08RRRR boxR08RRRR = true := by decide +kernel

theorem areaR08RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRR boxR08RRRR).symm.trans geometryR08RRRR) hit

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

theorem source_R08 : stationaryView.lookup (508,58,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(1875289517349849,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR09L : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(1875289517349849,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(1875289517349849,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR09RL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(1875289517349849,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit

def boxR09RR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(1875289517349849,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09RRL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(1875289517349849,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit

def boxR09RRR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(1875289517349849,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09RRRL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(1875289517349849,5243086002441118),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RRRL : EfficientHigh.check ruleR09RRRL boxR09RRRL = true := by decide +kernel

theorem areaR09RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRL boxR09RRRL).symm.trans geometryR09RRRL) hit

def boxR09RRRR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(5243086002441118,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 1, 6, 7, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) .done .done))

theorem geometryR09RRRR : EfficientHigh.check ruleR09RRRR boxR09RRRR = true := by decide +kernel

theorem areaR09RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRR boxR09RRRR).symm.trans geometryR09RRRR) hit

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRR 6 hit with left | right
  · exact areaR09RRRL p w left
  · exact areaR09RRRR p w right

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 2 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (508,58,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(3070898661240705,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10L : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(3070898661240705,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(3070898661240705,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10RL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(3070898661240705,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit

def boxR10RR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(3070898661240705,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RRL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(3070898661240705,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit

def boxR10RRR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(3070898661240705,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RRRL : Box := [(0,4716158501352293),(155633230544625685,162707468296654125),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(3070898661240705,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RRRLL : Box := [(0,4716158501352293),(155633230544625685,162707468296654125),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(3070898661240705,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR10RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRLL : EfficientHigh.check ruleR10RRRLL boxR10RRRLL = true := by decide +kernel

theorem areaR10RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLL boxR10RRRLL).symm.trans geometryR10RRRLL) hit

def boxR10RRRLR : Box := [(0,4716158501352293),(155633230544625685,162707468296654125),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(3070898661240705,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR10RRRLRL : Box := [(0,2358079250676146),(155633230544625685,162707468296654125),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(3070898661240705,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR10RRRLRLL : Box := [(0,2358079250676146),(155633230544625685,162707468296654125),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(3070898661240705,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR10RRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRLRLL : EfficientHigh.check ruleR10RRRLRLL boxR10RRRLRLL = true := by decide +kernel

theorem areaR10RRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLRLL boxR10RRRLRLL).symm.trans geometryR10RRRLRLL) hit

def boxR10RRRLRLR : Box := [(0,2358079250676146),(155633230544625685,162707468296654125),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(3070898661240705,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR10RRRLRLRL : Box := [(0,2358079250676146),(155633230544625685,162707468296654125),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(3070898661240705,5840890574386546),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR10RRRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 9, 1, 4, 10]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRLRLRL : EfficientHigh.check ruleR10RRRLRLRL boxR10RRRLRLRL = true := by decide +kernel

theorem areaR10RRRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLRLRL boxR10RRRLRLRL).symm.trans geometryR10RRRLRLRL) hit

def boxR10RRRLRLRR : Box := [(0,2358079250676146),(155633230544625685,162707468296654125),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(5840890574386546,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR10RRRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR10RRRLRLRR : EfficientHigh.check ruleR10RRRLRLRR boxR10RRRLRLRR = true := by decide +kernel

theorem areaR10RRRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLRLRR boxR10RRRLRLRR).symm.trans geometryR10RRRLRLRR) hit

theorem areaR10RRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRLRLR 6 hit with left | right
  · exact areaR10RRRLRLRL p w left
  · exact areaR10RRRLRLRR p w right

theorem areaR10RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRLRL 2 hit with left | right
  · exact areaR10RRRLRLL p w left
  · exact areaR10RRRLRLR p w right

def boxR10RRRLRR : Box := [(2358079250676146,4716158501352293),(155633230544625685,162707468296654125),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(3070898661240705,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR10RRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRLRR : EfficientHigh.check ruleR10RRRLRR boxR10RRRLRR = true := by decide +kernel

theorem areaR10RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLRR boxR10RRRLRR).symm.trans geometryR10RRRLRR) hit

theorem areaR10RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRLR 0 hit with left | right
  · exact areaR10RRRLRL p w left
  · exact areaR10RRRLRR p w right

theorem areaR10RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRL 8 hit with left | right
  · exact areaR10RRRLL p w left
  · exact areaR10RRRLR p w right

def boxR10RRRR : Box := [(0,4716158501352293),(162707468296654125,169781706048682566),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(3070898661240705,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 6]⟩,.terminal⟩] .done

theorem geometryR10RRRR : EfficientHigh.check ruleR10RRRR boxR10RRRR = true := by decide +kernel

theorem areaR10RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRR boxR10RRRR).symm.trans geometryR10RRRR) hit

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRR 1 hit with left | right
  · exact areaR10RRRL p w left
  · exact areaR10RRRR p w right

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 2 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (508,58,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(177330856623579,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR11L : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(177330856623579,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(177330856623579,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR11RL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(177330856623579,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit

def boxR11RR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(177330856623579,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11RRL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(177330856623579,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit

def boxR11RRR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(177330856623579,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11RRRL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(177330856623579,4394106672077983),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 4, 6, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR11RRRL : EfficientHigh.check ruleR11RRRL boxR11RRRL = true := by decide +kernel

theorem areaR11RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRL boxR11RRRL).symm.trans geometryR11RRRL) hit

def boxR11RRRR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(4394106672077983,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 4, 6, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11RRRR : EfficientHigh.check ruleR11RRRR boxR11RRRR = true := by decide +kernel

theorem areaR11RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRR boxR11RRRR).symm.trans geometryR11RRRR) hit

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRR 4 hit with left | right
  · exact areaR11RRRL p w left
  · exact areaR11RRRR p w right

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 2 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (508,58,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(25645297718098,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR12L : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(25645297718098,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(25645297718098,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 6]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (508,58,7,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(1021157708725032,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR13L : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(1021157708725032,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(1021157708725032,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR13RL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(1021157708725032,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit

def boxR13RR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(1021157708725032,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR13RRL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(1021157708725032,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit

def boxR13RRR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(1021157708725032,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR13RRRL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(1021157708725032,4816020098128710),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 1, 6, 4, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRL : EfficientHigh.check ruleR13RRRL boxR13RRRL = true := by decide +kernel

theorem areaR13RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRL boxR13RRRL).symm.trans geometryR13RRRL) hit

def boxR13RRRR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(4816020098128710,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR13RRRRL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(4816020098128710,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR13RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRRL : EfficientHigh.check ruleR13RRRRL boxR13RRRRL = true := by decide +kernel

theorem areaR13RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRL boxR13RRRRL).symm.trans geometryR13RRRRL) hit

def boxR13RRRRR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(4816020098128710,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR13RRRRRL : Box := [(0,2358079250676146),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(4816020098128710,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR13RRRRRLL : Box := [(0,2358079250676146),(141484755040568805,155633230544625685),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(4816020098128710,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR13RRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRRRLL : EfficientHigh.check ruleR13RRRRRLL boxR13RRRRRLL = true := by decide +kernel

theorem areaR13RRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRRLL boxR13RRRRRLL).symm.trans geometryR13RRRRRLL) hit

def boxR13RRRRRLR : Box := [(0,2358079250676146),(141484755040568805,155633230544625685),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(4816020098128710,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR13RRRRRLRL : Box := [(0,2358079250676146),(141484755040568805,148558992792597245),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(4816020098128710,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR13RRRRRLRLL : Box := [(0,2358079250676146),(141484755040568805,148558992792597245),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(4816020098128710,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,-538180155470775)]

def ruleR13RRRRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRRRLRLL : EfficientHigh.check ruleR13RRRRRLRLL boxR13RRRRRLRLL = true := by decide +kernel

theorem areaR13RRRRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRRLRLL boxR13RRRRRLRLL).symm.trans geometryR13RRRRRLRLL) hit

def boxR13RRRRRLRLR : Box := [(0,2358079250676146),(141484755040568805,148558992792597245),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(4816020098128710,8610882487532388),(2719696793371278,5439393586742556),(-538180155470775,0)]

def ruleR13RRRRRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 6, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRRRLRLR : EfficientHigh.check ruleR13RRRRRLRLR boxR13RRRRRLRLR = true := by decide +kernel

theorem areaR13RRRRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRRLRLR boxR13RRRRRLRLR).symm.trans geometryR13RRRRRLRLR) hit

theorem areaR13RRRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRRLRL 8 hit with left | right
  · exact areaR13RRRRRLRLL p w left
  · exact areaR13RRRRRLRLR p w right

def boxR13RRRRRLRR : Box := [(0,2358079250676146),(148558992792597245,155633230544625685),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(4816020098128710,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR13RRRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 6, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,0) .done .done))

theorem geometryR13RRRRRLRR : EfficientHigh.check ruleR13RRRRRLRR boxR13RRRRRLRR = true := by decide +kernel

theorem areaR13RRRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRRLRR boxR13RRRRRLRR).symm.trans geometryR13RRRRRLRR) hit

theorem areaR13RRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRRLR 1 hit with left | right
  · exact areaR13RRRRRLRL p w left
  · exact areaR13RRRRRLRR p w right

theorem areaR13RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRRL 2 hit with left | right
  · exact areaR13RRRRRLL p w left
  · exact areaR13RRRRRLR p w right

def boxR13RRRRRR : Box := [(2358079250676146,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(4816020098128710,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR13RRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRRRR : EfficientHigh.check ruleR13RRRRRR boxR13RRRRRR = true := by decide +kernel

theorem areaR13RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRRR boxR13RRRRRR).symm.trans geometryR13RRRRRR) hit

theorem areaR13RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRR 0 hit with left | right
  · exact areaR13RRRRRL p w left
  · exact areaR13RRRRRR p w right

theorem areaR13RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRR 8 hit with left | right
  · exact areaR13RRRRL p w left
  · exact areaR13RRRRR p w right

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRR 6 hit with left | right
  · exact areaR13RRRL p w left
  · exact areaR13RRRR p w right

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 2 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (508,58,8,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(1769185430704941,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR14L : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(1769185430704941,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(1769185430704941,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR14RL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(1769185430704941,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit

def boxR14RR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(1769185430704941,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14RRL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(1769185430704941,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit

def boxR14RRR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(1769185430704941,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14RRRL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(1769185430704941,5190033959118664),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR14RRRL : EfficientHigh.check ruleR14RRRL boxR14RRRL = true := by decide +kernel

theorem areaR14RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRL boxR14RRRL).symm.trans geometryR14RRRL) hit

def boxR14RRRR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(5190033959118664,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14RRRRL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(5190033959118664,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR14RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14RRRRL : EfficientHigh.check ruleR14RRRRL boxR14RRRRL = true := by decide +kernel

theorem areaR14RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRRL boxR14RRRRL).symm.trans geometryR14RRRRL) hit

def boxR14RRRRR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(5190033959118664,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR14RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 6, 4, 10]⟩,(.cut 3 6 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR14RRRRR : EfficientHigh.check ruleR14RRRRR boxR14RRRRR = true := by decide +kernel

theorem areaR14RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRRR boxR14RRRRR).symm.trans geometryR14RRRRR) hit

theorem areaR14RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRR 8 hit with left | right
  · exact areaR14RRRRL p w left
  · exact areaR14RRRRR p w right

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRR 6 hit with left | right
  · exact areaR14RRRL p w left
  · exact areaR14RRRR p w right

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (508,58,11,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(3164779618208960,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15L : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(3164779618208960,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(3164779618208960,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15RL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(3164779618208960,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit

def boxR15RR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(3164779618208960,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RRL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(3164779618208960,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit

def boxR15RRR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(3164779618208960,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RRRL : Box := [(0,4716158501352293),(155633230544625685,162707468296654125),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(3164779618208960,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RRRLL : Box := [(0,4716158501352293),(155633230544625685,162707468296654125),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(3164779618208960,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR15RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15RRRLL : EfficientHigh.check ruleR15RRRLL boxR15RRRLL = true := by decide +kernel

theorem areaR15RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLL boxR15RRRLL).symm.trans geometryR15RRRLL) hit

def boxR15RRRLR : Box := [(0,4716158501352293),(155633230544625685,162707468296654125),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(3164779618208960,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR15RRRLRL : Box := [(0,2358079250676146),(155633230544625685,162707468296654125),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(3164779618208960,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR15RRRLRLL : Box := [(0,2358079250676146),(155633230544625685,162707468296654125),(222838489188895868,224607048626902978),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(3164779618208960,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR15RRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15RRRLRLL : EfficientHigh.check ruleR15RRRLRLL boxR15RRRLRLL = true := by decide +kernel

theorem areaR15RRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRLL boxR15RRRLRLL).symm.trans geometryR15RRRLRLL) hit

def boxR15RRRLRLR : Box := [(0,2358079250676146),(155633230544625685,162707468296654125),(224607048626902978,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(3164779618208960,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR15RRRLRLRL : Box := [(0,2358079250676146),(155633230544625685,162707468296654125),(224607048626902978,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(3164779618208960,5887831052870674),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR15RRRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RRRLRLRL : EfficientHigh.check ruleR15RRRLRLRL boxR15RRRLRLRL = true := by decide +kernel

theorem areaR15RRRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRLRL boxR15RRRLRLRL).symm.trans geometryR15RRRLRLRL) hit

def boxR15RRRLRLRR : Box := [(0,2358079250676146),(155633230544625685,162707468296654125),(224607048626902978,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(5887831052870674,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR15RRRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RRRLRLRR : EfficientHigh.check ruleR15RRRLRLRR boxR15RRRLRLRR = true := by decide +kernel

theorem areaR15RRRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRLRR boxR15RRRLRLRR).symm.trans geometryR15RRRLRLRR) hit

theorem areaR15RRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRLR 6 hit with left | right
  · exact areaR15RRRLRLRL p w left
  · exact areaR15RRRLRLRR p w right

theorem areaR15RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRL 2 hit with left | right
  · exact areaR15RRRLRLL p w left
  · exact areaR15RRRLRLR p w right

def boxR15RRRLRR : Box := [(2358079250676146,4716158501352293),(155633230544625685,162707468296654125),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(3164779618208960,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR15RRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15RRRLRR : EfficientHigh.check ruleR15RRRLRR boxR15RRRLRR = true := by decide +kernel

theorem areaR15RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRR boxR15RRRLRR).symm.trans geometryR15RRRLRR) hit

theorem areaR15RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLR 0 hit with left | right
  · exact areaR15RRRLRL p w left
  · exact areaR15RRRLRR p w right

theorem areaR15RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRL 8 hit with left | right
  · exact areaR15RRRLL p w left
  · exact areaR15RRRLR p w right

def boxR15RRRR : Box := [(0,4716158501352293),(162707468296654125,169781706048682566),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(3164779618208960,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR15RRRR : EfficientHigh.check ruleR15RRRR boxR15RRRR = true := by decide +kernel

theorem areaR15RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRR boxR15RRRR).symm.trans geometryR15RRRR) hit

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRR 1 hit with left | right
  · exact areaR15RRRL p w left
  · exact areaR15RRRR p w right

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 2 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (508,58,12,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0508B000
