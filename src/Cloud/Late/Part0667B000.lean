import Cloud.Late.Part0667Holes
import Cloud.Middle.LateFirstP0667B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0667
def b0 : Box := [(56593902016227524,66026219018932111),(316572139403272702,318340698841279812),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(1198769589965359,3995113685826812),(-17678029156913310,-16318180760227671),(-1614540466412324,-1076360310941549),(0,5439393586742556),(4305441243766194,7768894545230784)]
theorem row0 : Reaches b0 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0667B000.areaR00
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((667,288,0,0),b0)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodNil)
end Part0667
end FifthStrict.CloudLate
