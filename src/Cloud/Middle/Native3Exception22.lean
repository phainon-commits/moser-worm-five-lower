import Dec03.DirectRoute
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3Exception22
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxWhole : Box := [(0,4716158501352293),(438602740625763297,442139859501777517),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-5439393586742557,0),(0,4305441243766194)]

def ruleWhole : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryWhole : EfficientHigh.check ruleWhole boxWhole = true := by decide +kernel

theorem areaWhole (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWhole) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWhole boxWhole).symm.trans geometryWhole) hit

theorem source_Whole : native3View.lookup (783,1980,6,0) = some boxWhole := by native_decide

#print axioms areaWhole
end FifthStrict.CloudMiddle.Native3Exception22
