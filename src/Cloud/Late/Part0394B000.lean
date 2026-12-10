import Cloud.Late.Part0394Holes
import Cloud.Middle.LateFirstP0394B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0394
def b0 : Box := [(58362461454234633,58951981266903670),(141484755040568805,148558992792597245),(212227132560853208,219301370312881648),(-16318180760227671,-13598483966856393),(0,538180155470774),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,5924167535816181)]
def b1 : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,6823347590505689)]
private def batchRows_Part0394B000 : List (LatePlan × Box) := [((.land b1 (394,564,2,0)),b1)]
private theorem batchOK_Part0394B000 : checkLateBatch batchRows_Part0394B000 = true := by native_decide
theorem row0 : Reaches b0 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0394B000.areaR00
theorem row1 : Reaches b1 := reaches_of_batch batchOK_Part0394B000 0 rfl
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((394,564,0,0),b0),((394,564,2,0),b1)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodCons _ _ (row1) (goodNil))
end Part0394
end FifthStrict.CloudLate
