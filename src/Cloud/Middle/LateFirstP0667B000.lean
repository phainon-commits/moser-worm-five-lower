import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0667B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(316572139403272702,318340698841279812),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(1198769589965359,3995113685826812),(-17678029156913310,-16318180760227671),(-1614540466412324,-1076360310941549),(0,5439393586742556),(4305441243766194,7768894545230784)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 9, 3, 10, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 3 6 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (667,288,0,0) = some boxR00 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0667B000
