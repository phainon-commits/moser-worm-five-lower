import Cloud.Late.Part0770Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0770
def b384 : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]
private def batchRows_Part0770B024 : List (LatePlan × Box) := [((.land b384 (770,5093,10,0)),b384)]
private theorem batchOK_Part0770B024 : checkLateBatch batchRows_Part0770B024 = true := by native_decide
theorem row384 : Reaches b384 := reaches_of_batch batchOK_Part0770B024 0 rfl
def batch024 : List (WormCoverage.Historical.Later.SourceId × Box) := [((770,5093,10,0),b384)]
theorem batchGood024 : Good batch024 :=
  goodCons _ _ (row384) (goodNil)
end Part0770
end FifthStrict.CloudLate
