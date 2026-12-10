import Cloud.Late.Part0526Holes
import Cloud.Middle.LateFirstP0526B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0526
def b0 : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(0,14148475504056880),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def b1 : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(14148475504056880,28296951008113761),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def b2 : Box := [(14148475504056880,16506554754733027),(254672559073023850,268821034577080730),(0,14148475504056880),(-5022966265613908,0),(6458161865649291,8610882487532388),(-5439393586742557,-153321986866081),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,8610882487532388)]
private def batchRows_Part0526B000 : List (LatePlan × Box) := [((.land b2 (526,43,0,0)),b2)]
private theorem batchOK_Part0526B000 : checkLateBatch batchRows_Part0526B000 = true := by native_decide
theorem row0 : Reaches b0 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0526B000.areaR00
theorem row1 : Reaches b1 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0526B000.areaR01
theorem row2 : Reaches b2 := reaches_of_batch batchOK_Part0526B000 0 rfl
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((526,35,0,0),b0),((526,35,1,0),b1),((526,43,0,0),b2)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodCons _ _ (row1) (goodCons _ _ (row2) (goodNil)))
end Part0526
end FifthStrict.CloudLate
