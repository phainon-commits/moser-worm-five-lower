import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0318B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,6944767518763359),(0,2719696793371278),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨71531285098526720,[0, 8, 3, 1, 6, 4]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨526308939401216,[0, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (318,67,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-5439393586742557,0),(4305441243766194,6105254034241017),(0,2719696793371278),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨71531285098526720,[0, 8, 3, 1, 6, 4]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨526308939401216,[0, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (318,67,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,10662963150126474),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(4305441243766194,6458161865649291)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (318,404,5,0) = some boxR02 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0318B000
