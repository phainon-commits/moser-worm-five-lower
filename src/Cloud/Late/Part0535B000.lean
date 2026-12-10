import Cloud.Late.Part0535Holes
import Cloud.Middle.LateFirstP0535B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0535
def b0 : Box := [(7074237752028440,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]
def b1 : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388)]
def b2 : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8534530260889800)]
def b3 : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,5439393586742556),(0,7595426696223578)]
private def batchRows_Part0535B000 : List (LatePlan × Box) := [((.land b0 (535,62,1,0)),b0)]
private theorem batchOK_Part0535B000 : checkLateBatch batchRows_Part0535B000 = true := by native_decide
theorem row0 : Reaches b0 := reaches_of_batch batchOK_Part0535B000 0 rfl
theorem row1 : Reaches b1 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0535B000.areaR00
theorem row2 : Reaches b2 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0535B000.areaR01
theorem row3 : Reaches b3 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0535B000.areaR02
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((535,62,1,0),b0),((535,62,2,0),b1),((535,62,3,0),b2),((535,62,4,0),b3)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodCons _ _ (row1) (goodCons _ _ (row2) (goodCons _ _ (row3) (goodNil))))
end Part0535
end FifthStrict.CloudLate
