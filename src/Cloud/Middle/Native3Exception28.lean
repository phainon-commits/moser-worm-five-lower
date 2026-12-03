import Dec03.DirectRoute
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3Exception28
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxWhole : Box := [(0,4716158501352293),(374934600857507334,382008838609535774),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]

def ruleWhole : FullHigh.Rule := .corner [⟨⟨37379402610997760,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨16902134026917632,[0, 9, 3, 11, 4]⟩,.terminal⟩,⟨⟨17776057400012544,[11, 8, 4, 0, 6, 1]⟩,.terminal⟩] .done

theorem geometryWhole : EfficientHigh.check ruleWhole boxWhole = true := by decide +kernel

theorem areaWhole (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWhole) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWhole boxWhole).symm.trans geometryWhole) hit

theorem source_Whole : native3View.lookup (894,5203,0,0) = some boxWhole := by native_decide

#print axioms areaWhole
end FifthStrict.CloudMiddle.Native3Exception28
