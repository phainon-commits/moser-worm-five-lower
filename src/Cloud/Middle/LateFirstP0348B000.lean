import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0348B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(1471684124504309,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨26223766012800256,[8, 10, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨45833828025127680,[4, 0, 2, 3, 10, 1]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (348,26,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2726634858813220,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (348,26,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-2719696793371279,0),(2562242663775091,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨20930594971056896,[0, 8, 10, 1, 4]⟩,.terminal⟩,⟨⟨21798425930913024,[4, 0, 2, 3, 10, 1]⟩,.terminal⟩,⟨⟨29328573135958016,[4, 0, 9, 2, 3, 1]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (348,26,4,0) = some boxR02 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0348B000
