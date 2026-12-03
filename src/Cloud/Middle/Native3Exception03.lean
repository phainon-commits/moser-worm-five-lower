import Dec03.DirectRoute
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3Exception03
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxWhole : Box := [(9432317002704587,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleWhole : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryWhole : EfficientHigh.check ruleWhole boxWhole = true := by decide +kernel

theorem areaWhole (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWhole) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWhole boxWhole).symm.trans geometryWhole) hit

theorem source_Whole : native3View.lookup (15,4534,2,0) = some boxWhole := by native_decide

#print axioms areaWhole
end FifthStrict.CloudMiddle.Native3Exception03
