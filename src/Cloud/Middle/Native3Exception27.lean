import Dec03.DirectRoute
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3Exception27
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxWhole : Box := [(0,4716158501352293),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(8159090380113834,9518938776799473),(0,4305441243766194)]

def ruleWhole : FullHigh.Rule := .corner [⟨⟨11669139066835712,[8, 4, 0, 9, 10, 11]⟩,.terminal⟩,⟨⟨46584750572063232,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨13803704399028992,[0, 10, 11, 8, 4]⟩,.terminal⟩] .done

theorem geometryWhole : EfficientHigh.check ruleWhole boxWhole = true := by decide +kernel

theorem areaWhole (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWhole) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWhole boxWhole).symm.trans geometryWhole) hit

theorem source_Whole : native3View.lookup (894,3802,2,0) = some boxWhole := by native_decide

#print axioms areaWhole
end FifthStrict.CloudMiddle.Native3Exception27
