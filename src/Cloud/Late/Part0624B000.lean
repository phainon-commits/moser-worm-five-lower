import Cloud.Late.Part0624Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0624
def b0 : Box := [(73100456770960552,75458536021636699),(226375608064910089,228144167502917199),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,5779355685913965),(-4305441243766195,0)]
private def batchRows_Part0624B000 : List (LatePlan × Box) := [((.land b0 (624,116,0,0)),b0)]
private theorem batchOK_Part0624B000 : checkLateBatch batchRows_Part0624B000 = true := by native_decide
theorem row0 : Reaches b0 := reaches_of_batch batchOK_Part0624B000 0 rfl
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((624,116,0,0),b0)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodNil)
end Part0624
end FifthStrict.CloudLate
