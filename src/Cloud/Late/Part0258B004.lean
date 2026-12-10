import Cloud.Late.Part0258Holes
import Cloud.Middle.LateFirstP0258B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0258
def b64 : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-4305441243766195,-312827235876558),(-21757574346970227,-19037877553598949),(-11232925748599557,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def b65 : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-4305441243766195,-312828677028439),(-19037877553598949,-16318180760227671),(-11236246162532824,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def b66 : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6982450037565494,-4305441243766195),(-19037877553598949,-16318180760227671),(-12543460269797444,-9754073334640353),(-8159090380113836,-5439393586742557),(0,2054042790879738)]
private def batchRows_Part0258B004 : List (LatePlan × Box) := [((.land b65 (258,1495,8,0)),b65)]
private theorem batchOK_Part0258B004 : checkLateBatch batchRows_Part0258B004 = true := by native_decide
theorem row64 : Reaches b64 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0258B000.areaR08
theorem row65 : Reaches b65 := reaches_of_batch batchOK_Part0258B004 0 rfl
theorem row66 : Reaches b66 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0258B000.areaR09
def batch004 : List (WormCoverage.Historical.Later.SourceId × Box) := [((258,1495,7,0),b64),((258,1495,8,0),b65),((258,1495,10,0),b66)]
theorem batchGood004 : Good batch004 :=
  goodCons _ _ (row64) (goodCons _ _ (row65) (goodCons _ _ (row66) (goodNil)))
end Part0258
end FifthStrict.CloudLate
