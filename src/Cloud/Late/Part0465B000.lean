import Cloud.Late.Part0465Holes
import Cloud.Middle.LateFirstP0465B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0465
def b0 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-8157289300550857,0),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-5995335939143681,0)]
theorem row0 : Reaches b0 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0465B000.areaR00
def b1 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]
theorem row1 : Reaches b1 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0465B000.areaR01
def b2 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]
theorem row2 : Reaches b2 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0465B000.areaR02
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((465,70,0,0),b0),((465,70,1,0),b1),((465,70,3,0),b2)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodCons _ _ (row1) (goodCons _ _ (row2) (goodNil)))
end Part0465
end FifthStrict.CloudLate
