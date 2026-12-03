import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0896B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(222838489188895868,226375608064910089),(-12238635570170754,-10878787173485114),(-6996342021120067,-6458161865649292),(-10878787173485114,-8159090380113836),(-6458161865649292,-4814999402309163),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 5, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (896,722,0,0) = some boxR00 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0896B000
