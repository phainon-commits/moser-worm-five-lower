import Dec03.DirectRoute
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3Exception23
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxWhole : Box := [(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(11839963420357033,12916323731298582),(-21757574346970227,-19037877553598949),(15069044353181679,17221764975064777),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleWhole : FullHigh.Rule := .corner [⟨⟨10228356472924160,[9, 1, 4, 8, 5]⟩,.terminal⟩,⟨⟨58464559672384256,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨3364677892619520,[9, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryWhole : EfficientHigh.check ruleWhole boxWhole = true := by decide +kernel

theorem areaWhole (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWhole) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWhole boxWhole).symm.trans geometryWhole) hit

theorem source_Whole : native3View.lookup (783,3526,0,0) = some boxWhole := by native_decide

#print axioms areaWhole
end FifthStrict.CloudMiddle.Native3Exception23
