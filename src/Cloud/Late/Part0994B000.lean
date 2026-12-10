import Cloud.Late.Part0994Holes
import Cloud.Middle.LateFirstP0994B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0994
def b0 : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(221069929750888758,222838489188895868),(0,10878787173485113),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,-1883155324315029),(-5439393586742557,0),(0,1076360310941548)]
def b1 : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,-1536289522166834),(-10878787173485114,0),(0,2152720621883097)]
private def batchRows_Part0994B000 : List (LatePlan × Box) := [((.land b0 (994,70,0,0)),b0)]
private theorem batchOK_Part0994B000 : checkLateBatch batchRows_Part0994B000 = true := by native_decide
theorem row0 : Reaches b0 := reaches_of_batch batchOK_Part0994B000 0 rfl
theorem row1 : Reaches b1 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0994B000.areaR00
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((994,70,0,0),b0),((994,70,1,0),b1)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodCons _ _ (row1) (goodNil))
end Part0994
end FifthStrict.CloudLate
