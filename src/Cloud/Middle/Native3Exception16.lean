import Dec03.DirectRoute
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3Exception16
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxWhole : Box := [(0,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,8842797190035550),(-14958332363542032,-13598483966856393),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(16145404664123228,16683584819594002),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleWhole : FullHigh.Rule := .corner [⟨⟨1896137766956032,[9, 10, 1, 4, 5]⟩,.terminal⟩,⟨⟨70161456270971904,[9, 1, 11, 5, 12]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryWhole : EfficientHigh.check ruleWhole boxWhole = true := by decide +kernel

theorem areaWhole (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWhole) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWhole boxWhole).symm.trans geometryWhole) hit

theorem source_Whole : native3View.lookup (527,656,2,0) = some boxWhole := by native_decide

#print axioms areaWhole
end FifthStrict.CloudMiddle.Native3Exception16
