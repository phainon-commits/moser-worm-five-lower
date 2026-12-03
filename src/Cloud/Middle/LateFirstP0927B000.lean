import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0927B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(424454265121706416,438602740625763297),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR00L : Box := [(0,2358079250676146),(424454265121706416,438602740625763297),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR00LL : Box := [(0,2358079250676146),(424454265121706416,438602740625763297),(215764251436867428,217532810874874538),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨24217486918099456,[0, 2, 12, 1, 9, 4, 10, 11]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2919600622479360,[0, 2, 12, 1, 9, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4413490983191552,[12, 1, 4, 10, 11, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40507015514157568,[11, 2, 12, 1, 9, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit

def boxR00LR : Box := [(0,2358079250676146),(424454265121706416,438602740625763297),(217532810874874538,219301370312881648),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR00LRL : Box := [(0,2358079250676146),(424454265121706416,438602740625763297),(217532810874874538,219301370312881648),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 12, 1, 8, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit

def boxR00LRR : Box := [(0,2358079250676146),(424454265121706416,438602740625763297),(217532810874874538,219301370312881648),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR00LRRL : Box := [(0,2358079250676146),(424454265121706416,438602740625763297),(217532810874874538,219301370312881648),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR00LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 12, 1, 8, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LRRL : EfficientHigh.check ruleR00LRRL boxR00LRRL = true := by decide +kernel

theorem areaR00LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRL boxR00LRRL).symm.trans geometryR00LRRL) hit

def boxR00LRRR : Box := [(0,2358079250676146),(424454265121706416,438602740625763297),(217532810874874538,219301370312881648),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR00LRRR : FullHigh.Rule := .corner [⟨⟨24217486918099456,[0, 2, 12, 1, 9, 4, 10, 11]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2919600622479360,[0, 2, 12, 1, 9, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4413490983191552,[12, 1, 4, 10, 11, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40507015514157568,[11, 2, 12, 1, 9, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LRRR : EfficientHigh.check ruleR00LRRR boxR00LRRR = true := by decide +kernel

theorem areaR00LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRR boxR00LRRR).symm.trans geometryR00LRRR) hit

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRR 8 hit with left | right
  · exact areaR00LRRL p w left
  · exact areaR00LRRR p w right

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 3 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(2358079250676146,4716158501352293),(424454265121706416,438602740625763297),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨24217486918099456,[0, 2, 12, 1, 9, 4, 10, 11]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2919600622479360,[0, 2, 12, 1, 9, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4413490983191552,[12, 1, 4, 10, 11, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40507015514157568,[11, 2, 12, 1, 9, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (927,179,8,0) = some boxR00 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0927B000
