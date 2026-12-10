import Cloud.Late.Part0818Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0818
def b0 : Box := [(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6119317785085375),(0,2152720621883097)]
def b1 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]
private def batchRows_Part0818B000 : List (LatePlan × Box) := [((.land b0 (818,489,0,0)),b0),((.land b1 (818,489,1,0)),b1)]
private theorem batchOK_Part0818B000 : checkLateBatch batchRows_Part0818B000 = true := by native_decide
theorem row0 : Reaches b0 := reaches_of_batch batchOK_Part0818B000 0 rfl
theorem row1 : Reaches b1 := reaches_of_batch batchOK_Part0818B000 1 rfl
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((818,489,0,0),b0),((818,489,1,0),b1)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodCons _ _ (row1) (goodNil))
end Part0818
end FifthStrict.CloudLate
