import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0368B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(0,3537118876014220),(16318180760227669,21757574346970226),(-12401447722315615,-8610882487532389),(5439393586742556,10878787173485113),(-13985403342938539,-8610882487532389),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨28479972552612864,[10, 1, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨18791962598525184,[1, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨24785658886789888,[10, 11, 1, 4, 0, 8, 2]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (368,330,0,0) = some boxR00 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0368B000
