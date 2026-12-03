import Cloud.Late.Part0193Holes
import Cloud.Middle.LateFirstP0193B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0193
def b16 : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
theorem row16 : Reaches b16 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0193B000.areaR02
def b17 : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
theorem row17 : Reaches b17 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0193B000.areaR03
def b18 : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
theorem row18 : Reaches b18 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0193B000.areaR04
def batch001 : List (WormCoverage.Historical.Later.SourceId × Box) := [((193,337,3,0),b16),((193,337,4,0),b17),((193,337,5,0),b18)]
theorem batchGood001 : Good batch001 :=
  goodCons _ _ (row16) (goodCons _ _ (row17) (goodCons _ _ (row18) (goodNil)))
end Part0193
end FifthStrict.CloudLate
