import Cloud.Late.Part0131Holes
import Cloud.Middle.LateFirstP0131B003
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0131
def b176 : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,5381801554707742)]
def b177 : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def b178 : Box := [(66026219018932111,75458536021636699),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]
private def batchRows_Part0131B011 : List (LatePlan × Box) := [((.land b176 (131,3608,0,0)),b176)]
private theorem batchOK_Part0131B011 : checkLateBatch batchRows_Part0131B011 = true := by native_decide
theorem row176 : Reaches b176 := reaches_of_batch batchOK_Part0131B011 0 rfl
theorem row177 : Reaches b177 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0131B003.areaR04
theorem row178 : Reaches b178 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0131B003.areaR05
def batch011 : List (WormCoverage.Historical.Later.SourceId × Box) := [((131,3608,0,0),b176),((131,3608,1,0),b177),((131,3608,2,0),b178)]
theorem batchGood011 : Good batch011 :=
  goodCons _ _ (row176) (goodCons _ _ (row177) (goodCons _ _ (row178) (goodNil)))
end Part0131
end FifthStrict.CloudLate
