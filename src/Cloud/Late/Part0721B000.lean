import Cloud.Late.Part0721Holes
import Cloud.Middle.LateFirstP0721B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0721
def b0 : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]
def b1 : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-4305441243766195,0)]
def b2 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]
private def batchRows_Part0721B000 : List (LatePlan × Box) := [((.land b0 (721,550,0,0)),b0),((.land b1 (721,550,1,0)),b1)]
private theorem batchOK_Part0721B000 : checkLateBatch batchRows_Part0721B000 = true := by native_decide
theorem row0 : Reaches b0 := reaches_of_batch batchOK_Part0721B000 0 rfl
theorem row1 : Reaches b1 := reaches_of_batch batchOK_Part0721B000 1 rfl
theorem row2 : Reaches b2 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0721B000.areaR00
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((721,550,0,0),b0),((721,550,1,0),b1),((721,550,2,0),b2)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodCons _ _ (row1) (goodCons _ _ (row2) (goodNil)))
end Part0721
end FifthStrict.CloudLate
