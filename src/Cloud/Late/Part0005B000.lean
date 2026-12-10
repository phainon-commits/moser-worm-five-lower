import Cloud.Late.Part0005Holes
import Cloud.Middle.LateFirstP0005B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0005
def b0 : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(21222713256085320,28296951008113761),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,3411553098782831),(-16318180760227671,-10878787173485114),(-12436291171912655,-8610882487532389)]
def b1 : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(21222713256085320,28296951008113761),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-10541853790099107,-8610882487532389)]
def b2 : Box := [(9432317002704587,18864634005409174),(99039328528398163,113187804032455044),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4843621399236970,-4305441243766195),(-21757574346970227,-16318180760227671),(0,5229270760224198),(-16318180760227671,-10878787173485114),(-8610882487532389,0)]
private def batchRows_Part0005B000 : List (LatePlan × Box) := [((.land b0 (5,73,4,0)),b0),((.land b1 (5,80,1,0)),b1)]
private theorem batchOK_Part0005B000 : checkLateBatch batchRows_Part0005B000 = true := by native_decide
theorem row0 : Reaches b0 := reaches_of_batch batchOK_Part0005B000 0 rfl
theorem row1 : Reaches b1 := reaches_of_batch batchOK_Part0005B000 1 rfl
theorem row2 : Reaches b2 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0005B000.areaR00
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((5,73,4,0),b0),((5,80,1,0),b1),((5,98,0,0),b2)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodCons _ _ (row1) (goodCons _ _ (row2) (goodNil)))
end Part0005
end FifthStrict.CloudLate
