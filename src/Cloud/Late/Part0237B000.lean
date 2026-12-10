import Cloud.Late.Part0237Holes
import Cloud.Middle.LateFirstP0237B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0237
def b0 : Box := [(0,18864634005409174),(81353734148327062,84890853024341283),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(1463691496173622,8610882487532388),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]
def b1 : Box := [(0,18864634005409174),(81353734148327062,84890853024341283),(219301370312881648,226375608064910089),(0,5439393586742556),(2026078679785498,8610882487532388),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]
private def batchRows_Part0237B000 : List (LatePlan × Box) := [((.land b0 (237,130,0,0)),b0)]
private theorem batchOK_Part0237B000 : checkLateBatch batchRows_Part0237B000 = true := by native_decide
theorem row0 : Reaches b0 := reaches_of_batch batchOK_Part0237B000 0 rfl
theorem row1 : Reaches b1 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0237B000.areaR00
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((237,130,0,0),b0),((237,130,1,0),b1)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodCons _ _ (row1) (goodNil))
end Part0237
end FifthStrict.CloudLate
