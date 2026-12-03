import Dec03.DirectRoute
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3Exception26
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxWhole : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(9518938776799473,10878787173485113),(-4305441243766195,0)]

def ruleWhole : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 11]⟩,.terminal⟩] (.branch (0,1) .done (.branch (2,1) .done .done))

theorem geometryWhole : EfficientHigh.check ruleWhole boxWhole = true := by decide +kernel

theorem areaWhole (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWhole) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWhole boxWhole).symm.trans geometryWhole) hit

theorem source_Whole : native3View.lookup (880,20897,4,0) = some boxWhole := by native_decide

#print axioms areaWhole
end FifthStrict.CloudMiddle.Native3Exception26
