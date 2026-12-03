import Cloud.Late.Part0460Holes
import Cloud.Middle.LateFirstP0460B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0460
def b0 : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(194541538180782106,198078657056796327),(0,21757574346970226),(0,6920433669256751),(-21757574346970227,-10878787173485114),(0,8698830222207561),(-10878787173485114,0),(-2152720621883098,0)]
theorem row0 : Reaches b0 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0460B000.areaR00
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((460,75,0,0),b0)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodNil)
end Part0460
end FifthStrict.CloudLate
