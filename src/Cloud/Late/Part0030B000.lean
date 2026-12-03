import Cloud.Late.Part0030Holes
import Cloud.Middle.LateFirstP0030B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0030
def b0 : Box := [(0,18864634005409174),(14148475504056880,17685594380071100),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
theorem row0 : Reaches b0 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0030B000.areaR00
def b1 : Box := [(0,18864634005409174),(14148475504056880,28296951008113761),(0,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
theorem row1 : Reaches b1 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0030B000.areaR01
def b2 : Box := [(0,18864634005409174),(14148475504056880,28296951008113761),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,7434871568067969),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
theorem row2 : Reaches b2 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0030B000.areaR02
def b3 : Box := [(0,18864634005409174),(14148475504056880,28296951008113761),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,7948260308309994),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
theorem row3 : Reaches b3 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0030B000.areaR03
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((30,112,0,0),b0),((30,112,1,0),b1),((30,112,2,0),b2),((30,112,3,0),b3)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodCons _ _ (row1) (goodCons _ _ (row2) (goodCons _ _ (row3) (goodNil))))
end Part0030
end FifthStrict.CloudLate
