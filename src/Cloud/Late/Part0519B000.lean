import Cloud.Late.Part0519Holes
import Cloud.Middle.LateFirstP0519B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0519
def b0 : Box := [(11790396253380733,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(464581970072315,6547363402460724),(-10878787173485114,-5439393586742557),(0,6784874599896959)]
def b1 : Box := [(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,7343155221224613),(-5439393586742557,0),(0,7641753244006502)]
def b2 : Box := [(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(120130097324391,5584145763949708),(-10878787173485114,-5439393586742557),(0,3211116974630991)]
private def batchRows_Part0519B000 : List (LatePlan × Box) := [((.land b0 (519,37,0,0)),b0)]
private theorem batchOK_Part0519B000 : checkLateBatch batchRows_Part0519B000 = true := by native_decide
theorem row0 : Reaches b0 := reaches_of_batch batchOK_Part0519B000 0 rfl
theorem row1 : Reaches b1 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0519B000.areaR00
theorem row2 : Reaches b2 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0519B000.areaR01
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((519,37,0,0),b0),((519,37,1,0),b1),((519,37,2,0),b2)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodCons _ _ (row1) (goodCons _ _ (row2) (goodNil)))
end Part0519
end FifthStrict.CloudLate
