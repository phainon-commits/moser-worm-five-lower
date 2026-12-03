import Cloud.Late.Part0080Holes
import Cloud.Middle.LateFirstP0080B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0080
def b0 : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(0,14148475504056880),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8001831526597491,0),(0,10878787173485113),(-8468054248086050,0)]
theorem row0 : Reaches b0 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0080B000.areaR00
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((80,165,0,0),b0)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodNil)
end Part0080
end FifthStrict.CloudLate
