import Cloud.Late.Part0368Holes
import Cloud.Middle.LateFirstP0368B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0368
def b0 : Box := [(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(0,3537118876014220),(16318180760227669,21757574346970226),(-12401447722315615,-8610882487532389),(5439393586742556,10878787173485113),(-13985403342938539,-8610882487532389),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292)]
def b1 : Box := [(66026219018932111,70742377520284405),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(-13637367325463169,-8610882487532389),(5439393586742556,10878787173485113),(-14522580456700306,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]
private def batchRows_Part0368B000 : List (LatePlan × Box) := [((.land b1 (368,330,1,0)),b1)]
private theorem batchOK_Part0368B000 : checkLateBatch batchRows_Part0368B000 = true := by native_decide
theorem row0 : Reaches b0 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0368B000.areaR00
theorem row1 : Reaches b1 := reaches_of_batch batchOK_Part0368B000 0 rfl
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((368,330,0,0),b0),((368,330,1,0),b1)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodCons _ _ (row1) (goodNil))
end Part0368
end FifthStrict.CloudLate
