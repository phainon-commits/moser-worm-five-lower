import Dec03.DirectRoute
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3Exception12
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxWhole : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleWhole : FullHigh.Rule := .corner [⟨⟨34303269651211776,[2, 1, 11, 5]⟩,.terminal⟩,⟨⟨37754324386716160,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryWhole : EfficientHigh.check ruleWhole boxWhole = true := by decide +kernel

theorem areaWhole (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWhole) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWhole boxWhole).symm.trans geometryWhole) hit

theorem source_Whole : native3View.lookup (527,2613,30,0) = some boxWhole := by native_decide

#print axioms areaWhole
end FifthStrict.CloudMiddle.Native3Exception12
