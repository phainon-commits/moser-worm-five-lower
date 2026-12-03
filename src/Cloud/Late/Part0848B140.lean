import Cloud.Late.Part0848Holes
import Cloud.Middle.LateFirstP0848B005
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0848
def b2240 : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(0,14148475504056880),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
theorem row2240 : Reaches b2240 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0848B005.areaR03
def batch140 : List (WormCoverage.Historical.Later.SourceId × Box) := [((848,4325,1,0),b2240)]
theorem batchGood140 : Good batch140 :=
  goodCons _ _ (row2240) (goodNil)
end Part0848
end FifthStrict.CloudLate
