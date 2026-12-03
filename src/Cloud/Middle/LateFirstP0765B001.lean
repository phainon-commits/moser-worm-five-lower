import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0765B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(297117985585194491,311266461089251372),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(3697364501502689,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 3, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (765,225,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(297117985585194491,311266461089251372),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(0,4716158501352293),(297117985585194491,311266461089251372),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(0,4716158501352293),(297117985585194491,311266461089251372),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01RL : Box := [(0,4716158501352293),(297117985585194491,311266461089251372),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(0,4716158501352293),(297117985585194491,311266461089251372),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RRL : Box := [(0,4716158501352293),(297117985585194491,311266461089251372),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit

def boxR01RRR : Box := [(0,4716158501352293),(297117985585194491,311266461089251372),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RRRL : Box := [(0,4716158501352293),(297117985585194491,311266461089251372),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 8, 5]⟩,.terminal⟩] .done

theorem geometryR01RRRL : EfficientHigh.check ruleR01RRRL boxR01RRRL = true := by decide +kernel

theorem areaR01RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRL boxR01RRRL).symm.trans geometryR01RRRL) hit

def boxR01RRRR : Box := [(0,4716158501352293),(297117985585194491,311266461089251372),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 3, 8, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRR : EfficientHigh.check ruleR01RRRR boxR01RRRR = true := by decide +kernel

theorem areaR01RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRR boxR01RRRR).symm.trans geometryR01RRRR) hit

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRR 4 hit with left | right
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

theorem source_R01 : stationaryView.lookup (765,225,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(282969510081137611,297117985585194491),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,14568752080656048),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(0,4716158501352293),(282969510081137611,297117985585194491),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,14568752080656048),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(0,4716158501352293),(282969510081137611,297117985585194491),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,14568752080656048),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02RL : Box := [(0,4716158501352293),(282969510081137611,297117985585194491),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,14568752080656048),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(0,4716158501352293),(282969510081137611,297117985585194491),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,14568752080656048),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RRL : Box := [(0,4716158501352293),(282969510081137611,297117985585194491),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,14568752080656048),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit

def boxR02RRR : Box := [(0,4716158501352293),(282969510081137611,297117985585194491),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,14568752080656048),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RRRL : Box := [(0,4716158501352293),(282969510081137611,290043747833166051),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,14568752080656048),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RRRLL : Box := [(0,4716158501352293),(282969510081137611,290043747833166051),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,14568752080656048),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR02RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRLL : EfficientHigh.check ruleR02RRRLL boxR02RRRLL = true := by decide +kernel

theorem areaR02RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLL boxR02RRRLL).symm.trans geometryR02RRRLL) hit

def boxR02RRRLR : Box := [(0,4716158501352293),(282969510081137611,290043747833166051),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,14568752080656048),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR02RRRLRL : Box := [(0,2358079250676146),(282969510081137611,290043747833166051),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,14568752080656048),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR02RRRLRLL : Box := [(0,2358079250676146),(282969510081137611,290043747833166051),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,14568752080656048),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR02RRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRLRLL : EfficientHigh.check ruleR02RRRLRLL boxR02RRRLRLL = true := by decide +kernel

theorem areaR02RRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLRLL boxR02RRRLRLL).symm.trans geometryR02RRRLRLL) hit

def boxR02RRRLRLR : Box := [(0,2358079250676146),(282969510081137611,290043747833166051),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,14568752080656048),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR02RRRLRLRL : Box := [(0,2358079250676146),(282969510081137611,290043747833166051),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,11589817284094218),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR02RRRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 9, 5]⟩,.terminal⟩] .done

theorem geometryR02RRRLRLRL : EfficientHigh.check ruleR02RRRLRLRL boxR02RRRLRLRL = true := by decide +kernel

theorem areaR02RRRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLRLRL boxR02RRRLRLRL).symm.trans geometryR02RRRLRLRL) hit

def boxR02RRRLRLRR : Box := [(0,2358079250676146),(282969510081137611,290043747833166051),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(11589817284094218,14568752080656048),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR02RRRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 8, 5]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRLRLRR : EfficientHigh.check ruleR02RRRLRLRR boxR02RRRLRLRR = true := by decide +kernel

theorem areaR02RRRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLRLRR boxR02RRRLRLRR).symm.trans geometryR02RRRLRLRR) hit

theorem areaR02RRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRLRLR 6 hit with left | right
  · exact areaR02RRRLRLRL p w left
  · exact areaR02RRRLRLRR p w right

theorem areaR02RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRLRL 2 hit with left | right
  · exact areaR02RRRLRLL p w left
  · exact areaR02RRRLRLR p w right

def boxR02RRRLRR : Box := [(2358079250676146,4716158501352293),(282969510081137611,290043747833166051),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,14568752080656048),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR02RRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRLRR : EfficientHigh.check ruleR02RRRLRR boxR02RRRLRR = true := by decide +kernel

theorem areaR02RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLRR boxR02RRRLRR).symm.trans geometryR02RRRLRR) hit

theorem areaR02RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRLR 0 hit with left | right
  · exact areaR02RRRLRL p w left
  · exact areaR02RRRLRR p w right

theorem areaR02RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRL 8 hit with left | right
  · exact areaR02RRRLL p w left
  · exact areaR02RRRLR p w right

def boxR02RRRR : Box := [(0,4716158501352293),(290043747833166051,297117985585194491),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,14568752080656048),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RRRRL : Box := [(0,4716158501352293),(290043747833166051,297117985585194491),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,14568752080656048),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR02RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRRL : EfficientHigh.check ruleR02RRRRL boxR02RRRRL = true := by decide +kernel

theorem areaR02RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRL boxR02RRRRL).symm.trans geometryR02RRRRL) hit

def boxR02RRRRR : Box := [(0,4716158501352293),(290043747833166051,297117985585194491),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,14568752080656048),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR02RRRRRL : Box := [(0,2358079250676146),(290043747833166051,297117985585194491),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,14568752080656048),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR02RRRRRLL : Box := [(0,2358079250676146),(290043747833166051,297117985585194491),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,14568752080656048),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR02RRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRRRLL : EfficientHigh.check ruleR02RRRRRLL boxR02RRRRRLL = true := by decide +kernel

theorem areaR02RRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRRLL boxR02RRRRRLL).symm.trans geometryR02RRRRRLL) hit

def boxR02RRRRRLR : Box := [(0,2358079250676146),(290043747833166051,297117985585194491),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,14568752080656048),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR02RRRRRLRL : Box := [(0,2358079250676146),(290043747833166051,297117985585194491),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,11589817284094218),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR02RRRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 9, 5]⟩,.terminal⟩] .done

theorem geometryR02RRRRRLRL : EfficientHigh.check ruleR02RRRRRLRL boxR02RRRRRLRL = true := by decide +kernel

theorem areaR02RRRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRRLRL boxR02RRRRRLRL).symm.trans geometryR02RRRRRLRL) hit

def boxR02RRRRRLRR : Box := [(0,2358079250676146),(290043747833166051,297117985585194491),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(11589817284094218,14568752080656048),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR02RRRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 8, 5]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRRRLRR : EfficientHigh.check ruleR02RRRRRLRR boxR02RRRRRLRR = true := by decide +kernel

theorem areaR02RRRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRRLRR boxR02RRRRRLRR).symm.trans geometryR02RRRRRLRR) hit

theorem areaR02RRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRRRLR 6 hit with left | right
  · exact areaR02RRRRRLRL p w left
  · exact areaR02RRRRRLRR p w right

theorem areaR02RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRRRL 2 hit with left | right
  · exact areaR02RRRRRLL p w left
  · exact areaR02RRRRRLR p w right

def boxR02RRRRRR : Box := [(2358079250676146,4716158501352293),(290043747833166051,297117985585194491),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,14568752080656048),(2719696793371278,5439393586742556),(-1076360310941549,0)]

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
  rcases closedChildren_cover (nativeCoord p) boxR02RRR 1 hit with left | right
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

theorem source_R02 : stationaryView.lookup (765,225,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR03L : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR03RL : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03RRL : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit

def boxR03RRR : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03RRRL : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 9, 1, 4, 5]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRL : EfficientHigh.check ruleR03RRRL boxR03RRRL = true := by decide +kernel

theorem areaR03RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRL boxR03RRRL).symm.trans geometryR03RRRL) hit

def boxR03RRRR : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 9, 1, 4, 5]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRR : EfficientHigh.check ruleR03RRRR boxR03RRRR = true := by decide +kernel

theorem areaR03RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRR boxR03RRRR).symm.trans geometryR03RRRR) hit

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRR 4 hit with left | right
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

theorem source_R03 : stationaryView.lookup (765,225,6,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04RL : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RRL : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit

def boxR04RRR : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RRRL : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 9, 1, 4, 5]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRL : EfficientHigh.check ruleR04RRRL boxR04RRRL = true := by decide +kernel

theorem areaR04RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRL boxR04RRRL).symm.trans geometryR04RRRL) hit

def boxR04RRRR : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 9, 1, 4, 5]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRR : EfficientHigh.check ruleR04RRRR boxR04RRRR = true := by decide +kernel

theorem areaR04RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRR boxR04RRRR).symm.trans geometryR04RRRR) hit

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRR 4 hit with left | right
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

theorem source_R04 : stationaryView.lookup (765,225,7,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR05L : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR05RL : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RRL : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit

def boxR05RRR : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RRRL : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 9, 1, 8, 4, 5]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05RRRL : EfficientHigh.check ruleR05RRRL boxR05RRRL = true := by decide +kernel

theorem areaR05RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRL boxR05RRRL).symm.trans geometryR05RRRL) hit

def boxR05RRRR : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 9, 1, 8, 4, 5]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05RRRR : EfficientHigh.check ruleR05RRRR boxR05RRRR = true := by decide +kernel

theorem areaR05RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRR boxR05RRRR).symm.trans geometryR05RRRR) hit

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRR 4 hit with left | right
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

theorem source_R05 : stationaryView.lookup (765,225,8,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR06L : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR06RL : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RRL : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit

def boxR06RRR : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RRRL : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRL : EfficientHigh.check ruleR06RRRL boxR06RRRL = true := by decide +kernel

theorem areaR06RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRL boxR06RRRL).symm.trans geometryR06RRRL) hit

def boxR06RRRR : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 3, 1, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR06RRRR : EfficientHigh.check ruleR06RRRR boxR06RRRR = true := by decide +kernel

theorem areaR06RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRR boxR06RRRR).symm.trans geometryR06RRRR) hit

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRR 4 hit with left | right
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

theorem source_R06 : stationaryView.lookup (765,225,9,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR07L : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 9, 1, 8, 4, 5]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (765,225,10,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08L : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 9, 1, 8, 4]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (1,1) .done (.branch (0,0) .done (.branch (2,1) .done .done))) .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (765,225,11,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR09L : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 3, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,3) .done (.branch (0,0) .done .done)) .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (765,225,12,0) = some boxR09 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0765B001
