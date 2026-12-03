import Cloud.Late.Part0593Holes
import Cloud.Middle.LateFirstP0593B004
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0593
def b1744 : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
theorem row1744 : Reaches b1744 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0593B004.areaR08
def batch109 : List (WormCoverage.Historical.Later.SourceId × Box) := [((593,2482,4,0),b1744)]
theorem batchGood109 (stop : Holes) : Good batch109 :=
  goodCons _ _ (row1744) (goodNil)
end Part0593
end FifthStrict.CloudLate
