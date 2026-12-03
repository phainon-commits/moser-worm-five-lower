import Cloud.Late.Part0784Holes
import Cloud.Middle.LateFirstP0784B008
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0784
def b2480 : Box := [(61310060517579817,66026219018932111),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-4305441243766195,-29249618571875),(-10878787173485114,-8159090380113836),(-11329191091354526,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]
theorem row2480 : Reaches b2480 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0784B008.areaR10
def batch155 : List (WormCoverage.Historical.Later.SourceId × Box) := [((784,14234,2,0),b2480)]
theorem batchGood155 : Good batch155 :=
  goodCons _ _ (row2480) (goodNil)
end Part0784
end FifthStrict.CloudLate
