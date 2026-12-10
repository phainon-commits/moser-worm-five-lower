import Cloud.Late.Part0563Holes
import Cloud.Middle.LateFirstP0563B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0563
def b0 : Box := [(63668139768255964,66026219018932111),(318340698841279812,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,3399620991714097),(0,4305441243766194)]
def b1 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,4305441243766194)]
private def batchRows_Part0563B000 : List (LatePlan × Box) := [((.land b1 (563,266,1,0)),b1)]
private theorem batchOK_Part0563B000 : checkLateBatch batchRows_Part0563B000 = true := by native_decide
theorem row0 : Reaches b0 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0563B000.areaR00
theorem row1 : Reaches b1 := reaches_of_batch batchOK_Part0563B000 0 rfl
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((563,266,0,0),b0),((563,266,1,0),b1)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodCons _ _ (row1) (goodNil))
end Part0563
end FifthStrict.CloudLate
