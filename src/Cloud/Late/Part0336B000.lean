import Cloud.Late.Part0336Holes
import Cloud.Middle.LateFirstP0336B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0336
def b0 : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(0,14148475504056880),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-7907939760990131,0),(0,10878787173485113),(-8468054248086050,0)]
theorem row0 : Reaches b0 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0336B000.areaR00
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((336,247,0,0),b0)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodNil)
end Part0336
end FifthStrict.CloudLate
