import Cloud.Late.Part0620Holes
import Cloud.Middle.LateFirstP0620B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0620
def b0 : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(4365301648861322,8595276974391595),(-5439393586742557,0),(-2152720621883098,0)]
def b1 : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
private def batchRows_Part0620B000 : List (LatePlan × Box) := [((.land b1 (620,105,1,0)),b1)]
private theorem batchOK_Part0620B000 : checkLateBatch batchRows_Part0620B000 = true := by native_decide
theorem row0 : Reaches b0 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0620B000.areaR00
theorem row1 : Reaches b1 := reaches_of_batch batchOK_Part0620B000 0 rfl
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((620,105,0,0),b0),((620,105,1,0),b1)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodCons _ _ (row1) (goodNil))
end Part0620
end FifthStrict.CloudLate
