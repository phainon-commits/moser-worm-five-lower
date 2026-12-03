import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0765B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624777846760907,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624777846760907,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624777846760907,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR00RL : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624777846760907,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624777846760907,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00RRL : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624777846760907,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit

def boxR00RRR : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624777846760907,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00RRRL : Box := [(0,4716158501352293),(226375608064910089,233449845816938529),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624777846760907,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 1, 5, 4, 6]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRL : EfficientHigh.check ruleR00RRRL boxR00RRRL = true := by decide +kernel

theorem areaR00RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRL boxR00RRRL).symm.trans geometryR00RRRL) hit

def boxR00RRRR : Box := [(0,4716158501352293),(233449845816938529,240524083568966969),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624777846760907,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00RRRRL : Box := [(0,4716158501352293),(233449845816938529,240524083568966969),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624777846760907,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR00RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRRL : EfficientHigh.check ruleR00RRRRL boxR00RRRRL = true := by decide +kernel

theorem areaR00RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRRL boxR00RRRRL).symm.trans geometryR00RRRRL) hit

def boxR00RRRRR : Box := [(0,4716158501352293),(233449845816938529,240524083568966969),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624777846760907,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR00RRRRRL : Box := [(0,2358079250676146),(233449845816938529,240524083568966969),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624777846760907,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR00RRRRRLL : Box := [(0,2358079250676146),(233449845816938529,240524083568966969),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624777846760907,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR00RRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRRRLL : EfficientHigh.check ruleR00RRRRRLL boxR00RRRRRLL = true := by decide +kernel

theorem areaR00RRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRRRLL boxR00RRRRRLL).symm.trans geometryR00RRRRRLL) hit

def boxR00RRRRRLR : Box := [(0,2358079250676146),(233449845816938529,240524083568966969),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624777846760907,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR00RRRRRLRL : Box := [(0,2358079250676146),(233449845816938529,240524083568966969),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624777846760907,5617830167146647),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR00RRRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 12, 9, 1, 5, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00RRRRRLRL : EfficientHigh.check ruleR00RRRRRLRL boxR00RRRRRLRL = true := by decide +kernel

theorem areaR00RRRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRRRLRL boxR00RRRRRLRL).symm.trans geometryR00RRRRRLRL) hit

def boxR00RRRRRLRR : Box := [(0,2358079250676146),(233449845816938529,240524083568966969),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(5617830167146647,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR00RRRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 12, 9, 1, 5, 4, 6]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00RRRRRLRR : EfficientHigh.check ruleR00RRRRRLRR boxR00RRRRRLRR = true := by decide +kernel

theorem areaR00RRRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRRRLRR boxR00RRRRRLRR).symm.trans geometryR00RRRRRLRR) hit

theorem areaR00RRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRRRLR 6 hit with left | right
  · exact areaR00RRRRRLRL p w left
  · exact areaR00RRRRRLRR p w right

theorem areaR00RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRRRL 2 hit with left | right
  · exact areaR00RRRRRLL p w left
  · exact areaR00RRRRRLR p w right

def boxR00RRRRRR : Box := [(2358079250676146,4716158501352293),(233449845816938529,240524083568966969),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624777846760907,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR00RRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRRRR : EfficientHigh.check ruleR00RRRRRR boxR00RRRRRR = true := by decide +kernel

theorem areaR00RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRRRR boxR00RRRRRR).symm.trans geometryR00RRRRRR) hit

theorem areaR00RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRRR 0 hit with left | right
  · exact areaR00RRRRRL p w left
  · exact areaR00RRRRRR p w right

theorem areaR00RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRR 8 hit with left | right
  · exact areaR00RRRRL p w left
  · exact areaR00RRRRR p w right

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRR 1 hit with left | right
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

theorem source_R00 : stationaryView.lookup (765,35,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 4, 6]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (765,35,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624717318381915,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624717318381915,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624717318381915,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02RL : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624717318381915,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624717318381915,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RRL : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624717318381915,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit

def boxR02RRR : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624717318381915,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RRRL : Box := [(0,4716158501352293),(226375608064910089,233449845816938529),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624717318381915,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 1, 4, 6]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRL : EfficientHigh.check ruleR02RRRL boxR02RRRL = true := by decide +kernel

theorem areaR02RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRL boxR02RRRL).symm.trans geometryR02RRRL) hit

def boxR02RRRR : Box := [(0,4716158501352293),(233449845816938529,240524083568966969),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624717318381915,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RRRRL : Box := [(0,4716158501352293),(233449845816938529,240524083568966969),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624717318381915,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR02RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRRL : EfficientHigh.check ruleR02RRRRL boxR02RRRRL = true := by decide +kernel

theorem areaR02RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRL boxR02RRRRL).symm.trans geometryR02RRRRL) hit

def boxR02RRRRR : Box := [(0,4716158501352293),(233449845816938529,240524083568966969),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624717318381915,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR02RRRRRL : Box := [(0,2358079250676146),(233449845816938529,240524083568966969),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624717318381915,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR02RRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 12, 3, 1, 4, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (0,0) .done .done)))

theorem geometryR02RRRRRL : EfficientHigh.check ruleR02RRRRRL boxR02RRRRRL = true := by decide +kernel

theorem areaR02RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRRL boxR02RRRRRL).symm.trans geometryR02RRRRRL) hit

def boxR02RRRRRR : Box := [(2358079250676146,4716158501352293),(233449845816938529,240524083568966969),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624717318381915,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR02RRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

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

theorem source_R02 : stationaryView.lookup (765,35,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3103692072287366,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 3, 1, 4, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,3) .done (.branch (2,1) .done (.branch (0,1) (.branch (0,0) (.branch (1,1) .done .done) .done) .done))))

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (765,35,8,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 9, 1, 5, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,0) .done (.branch (1,1) .done (.branch (1,3) .done .done))) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (765,35,11,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR05L : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR05RL : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RRL : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit

def boxR05RRR : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RRRL : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(0,4305441243766194),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 1, 5, 4, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) (.branch (2,3) .done (.branch (2,0) .done (.branch (1,0) .done .done))) .done) .done))

theorem geometryR05RRRL : EfficientHigh.check ruleR05RRRL boxR05RRRL = true := by decide +kernel

theorem areaR05RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRL boxR05RRRL).symm.trans geometryR05RRRL) hit

def boxR05RRRR : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 12, 3, 1, 5, 4, 6]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] .done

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

theorem source_R05 : stationaryView.lookup (765,35,13,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(2106812008145592,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR06L : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(2106812008145592,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(2106812008145592,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR06RL : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(2106812008145592,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(2106812008145592,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RRL : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(2106812008145592,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit

def boxR06RRR : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(2106812008145592,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RRRL : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(2106812008145592,5358847247838990),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 12, 3, 1, 5, 4]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRL : EfficientHigh.check ruleR06RRRL boxR06RRRL = true := by decide +kernel

theorem areaR06RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRL boxR06RRRL).symm.trans geometryR06RRRL) hit

def boxR06RRRR : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(5358847247838990,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 1, 5, 4, 6]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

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

theorem source_R06 : stationaryView.lookup (765,35,14,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(16318180760227669,21757574346970226),(459015520932885,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 5, 4, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done .done))

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (765,35,17,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08L : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08RL : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08RRL : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit

def boxR08RRR : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08RRRL : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,4305441243766194),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 1, 5, 4, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR08RRRL : EfficientHigh.check ruleR08RRRL boxR08RRRL = true := by decide +kernel

theorem areaR08RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRL boxR08RRRL).symm.trans geometryR08RRRL) hit

def boxR08RRRR : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,0) .done .done)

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

theorem source_R08 : stationaryView.lookup (765,35,20,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(2400531731811113,7809627261988543),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR09L : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(2400531731811113,7809627261988543),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(2400531731811113,7809627261988543),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR09RL : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(2400531731811113,7809627261988543),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit

def boxR09RR : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(2400531731811113,7809627261988543),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09RRL : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(2400531731811113,7809627261988543),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit

def boxR09RRR : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2400531731811113,7809627261988543),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09RRRL : Box := [(0,4716158501352293),(240524083568966969,247598321320995409),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2400531731811113,7809627261988543),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 5, 4, 6]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRL : EfficientHigh.check ruleR09RRRL boxR09RRRL = true := by decide +kernel

theorem areaR09RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRL boxR09RRRL).symm.trans geometryR09RRRL) hit

def boxR09RRRR : Box := [(0,4716158501352293),(247598321320995409,254672559073023850),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2400531731811113,7809627261988543),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09RRRRL : Box := [(0,4716158501352293),(247598321320995409,254672559073023850),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2400531731811113,7809627261988543),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR09RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRRL : EfficientHigh.check ruleR09RRRRL boxR09RRRRL = true := by decide +kernel

theorem areaR09RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRRL boxR09RRRRL).symm.trans geometryR09RRRRL) hit

def boxR09RRRRR : Box := [(0,4716158501352293),(247598321320995409,254672559073023850),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2400531731811113,7809627261988543),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR09RRRRRL : Box := [(0,2358079250676146),(247598321320995409,254672559073023850),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2400531731811113,7809627261988543),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR09RRRRRLL : Box := [(0,2358079250676146),(247598321320995409,254672559073023850),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(2400531731811113,7809627261988543),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR09RRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRRRLL : EfficientHigh.check ruleR09RRRRRLL boxR09RRRRRLL = true := by decide +kernel

theorem areaR09RRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRRRLL boxR09RRRRRLL).symm.trans geometryR09RRRRRLL) hit

def boxR09RRRRRLR : Box := [(0,2358079250676146),(247598321320995409,254672559073023850),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(2400531731811113,7809627261988543),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR09RRRRRLRL : Box := [(0,2358079250676146),(247598321320995409,254672559073023850),(224607048626902978,226375608064910089),(10878787173485113,13598483966856391),(2400531731811113,7809627261988543),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR09RRRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 5, 4, 6]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRRRLRL : EfficientHigh.check ruleR09RRRRRLRL boxR09RRRRRLRL = true := by decide +kernel

theorem areaR09RRRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRRRLRL boxR09RRRRRLRL).symm.trans geometryR09RRRRRLRL) hit

def boxR09RRRRRLRR : Box := [(0,2358079250676146),(247598321320995409,254672559073023850),(224607048626902978,226375608064910089),(13598483966856391,16318180760227669),(2400531731811113,7809627261988543),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR09RRRRRLRRL : Box := [(0,2358079250676146),(247598321320995409,254672559073023850),(224607048626902978,226375608064910089),(13598483966856391,16318180760227669),(2400531731811113,7809627261988543),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-1076360310941549,-538180155470775)]

def ruleR09RRRRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRRRLRRL : EfficientHigh.check ruleR09RRRRRLRRL boxR09RRRRRLRRL = true := by decide +kernel

theorem areaR09RRRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRRRLRRL boxR09RRRRRLRRL).symm.trans geometryR09RRRRRLRRL) hit

def boxR09RRRRRLRRR : Box := [(0,2358079250676146),(247598321320995409,254672559073023850),(224607048626902978,226375608064910089),(13598483966856391,16318180760227669),(2400531731811113,7809627261988543),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-538180155470775,0)]

def ruleR09RRRRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRRRLRRR : EfficientHigh.check ruleR09RRRRRLRRR boxR09RRRRRLRRR = true := by decide +kernel

theorem areaR09RRRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRRRLRRR boxR09RRRRRLRRR).symm.trans geometryR09RRRRRLRRR) hit

theorem areaR09RRRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRRRLRR 8 hit with left | right
  · exact areaR09RRRRRLRRL p w left
  · exact areaR09RRRRRLRRR p w right

theorem areaR09RRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRRRLR 3 hit with left | right
  · exact areaR09RRRRRLRL p w left
  · exact areaR09RRRRRLRR p w right

theorem areaR09RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRRRL 2 hit with left | right
  · exact areaR09RRRRRLL p w left
  · exact areaR09RRRRRLR p w right

def boxR09RRRRRR : Box := [(2358079250676146,4716158501352293),(247598321320995409,254672559073023850),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2400531731811113,7809627261988543),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR09RRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRRRR : EfficientHigh.check ruleR09RRRRRR boxR09RRRRRR = true := by decide +kernel

theorem areaR09RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRRRR boxR09RRRRRR).symm.trans geometryR09RRRRRR) hit

theorem areaR09RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRRR 0 hit with left | right
  · exact areaR09RRRRRL p w left
  · exact areaR09RRRRRR p w right

theorem areaR09RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRR 8 hit with left | right
  · exact areaR09RRRRL p w left
  · exact areaR09RRRRR p w right

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRR 1 hit with left | right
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

theorem source_R09 : stationaryView.lookup (765,35,22,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(495760570436586,7446121920225110),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10L : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(495760570436586,7446121920225110),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(495760570436586,7446121920225110),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (765,35,24,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]

def boxR11L : Box := [(0,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨62497457543277568,[4, 0, 2, 12, 3, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1144658008581888,[0, 2, 12, 3, 4]⟩,.terminal⟩,⟨⟨8415478486068480,[1, 4, 10, 0, 2, 12]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(0,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def boxR11RL : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def boxR11RLL : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨62497457543277568,[4, 0, 2, 12, 3, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1144658008581888,[0, 2, 12, 3, 4]⟩,.terminal⟩,⟨⟨8415478486068480,[1, 4, 10, 0, 2, 12]⟩,.terminal⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit

def boxR11RLR : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-1076360310941549,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 10, 0, 2, 12]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨62497457543277568,[4, 0, 2, 12, 3, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1144658008581888,[0, 2, 12, 3, 4]⟩,.terminal⟩,⟨⟨8415478486068480,[1, 4, 10, 0, 2, 12]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 0 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (765,215,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]

def boxR12L : Box := [(0,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨62497457543277568,[4, 0, 2, 12, 3, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1144658008581888,[0, 2, 12, 3, 4]⟩,.terminal⟩,⟨⟨8415478486068480,[1, 4, 10, 0, 2, 12]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(0,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RL : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RLL : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨62497457543277568,[4, 0, 2, 12, 3, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1144658008581888,[0, 2, 12, 3, 4]⟩,.terminal⟩,⟨⟨8415478486068480,[1, 4, 10, 0, 2, 12]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit

def boxR12RLR : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-1076360310941549,0)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 3, 1, 8, 4, 5, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (1,3) .done .done) .done)

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨62497457543277568,[4, 0, 2, 12, 3, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1144658008581888,[0, 2, 12, 3, 4]⟩,.terminal⟩,⟨⟨8415478486068480,[1, 4, 10, 0, 2, 12]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 0 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (765,215,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]

def boxR13L : Box := [(0,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨62497457543277568,[4, 0, 2, 12, 3, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1144658008581888,[0, 2, 12, 3, 4]⟩,.terminal⟩,⟨⟨8415478486068480,[1, 4, 10, 0, 2, 12]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(0,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 3, 1, 4, 5, 10]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] (.branch (0,1) .done (.branch (1,1) .done .done))

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (765,215,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]

def boxR14L : Box := [(0,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨62497457543277568,[4, 0, 2, 12, 3, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1144658008581888,[0, 2, 12, 3, 4]⟩,.terminal⟩,⟨⟨8415478486068480,[1, 4, 10, 0, 2, 12]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(0,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 3, 1, 8, 4, 5, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] (.branch (0,1) .done .done)

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit

def boxR14RR : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨62497457543277568,[4, 0, 2, 12, 3, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1144658008581888,[0, 2, 12, 3, 4]⟩,.terminal⟩,⟨⟨8415478486068480,[1, 4, 10, 0, 2, 12]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 0 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (765,215,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(297117985585194491,311266461089251372),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15L : Box := [(0,4716158501352293),(297117985585194491,311266461089251372),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(0,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(0,4716158501352293),(297117985585194491,311266461089251372),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15RL : Box := [(0,4716158501352293),(297117985585194491,311266461089251372),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit

def boxR15RR : Box := [(0,4716158501352293),(297117985585194491,311266461089251372),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RRL : Box := [(0,4716158501352293),(297117985585194491,311266461089251372),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(0,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 2, 12, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit

def boxR15RRR : Box := [(0,4716158501352293),(297117985585194491,311266461089251372),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RRRL : Box := [(0,4716158501352293),(297117985585194491,311266461089251372),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 8, 5]⟩,.terminal⟩] .done

theorem geometryR15RRRL : EfficientHigh.check ruleR15RRRL boxR15RRRL = true := by decide +kernel

theorem areaR15RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRL boxR15RRRL).symm.trans geometryR15RRRL) hit

def boxR15RRRR : Box := [(0,4716158501352293),(297117985585194491,311266461089251372),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 9, 8, 4]⟩,(.cut 2 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RRRR : EfficientHigh.check ruleR15RRRR boxR15RRRR = true := by decide +kernel

theorem areaR15RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRR boxR15RRRR).symm.trans geometryR15RRRR) hit

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRR 4 hit with left | right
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

theorem source_R15 : stationaryView.lookup (765,225,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0765B000
