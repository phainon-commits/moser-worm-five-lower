import Cloud.Late.Part1008Holes
import Cloud.Late.Part1008B000
import Cloud.Late.Part1008B001
import Cloud.Late.Part1008B002
import Cloud.Late.Part1008B003
import Cloud.Late.Part1008B004
import Cloud.Late.Part1008B005
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part1008
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002 ++ batch003 ++ batch004 ++ batch005
theorem exactRows : decode 1008 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 1008) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (goodAppend (batchGood003) (goodAppend (batchGood004) (batchGood005)))))
end Part1008
end FifthStrict.CloudLate
