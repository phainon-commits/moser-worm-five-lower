import Cloud.Late.Part1020Holes
import Cloud.Late.Part1020B000
import Cloud.Late.Part1020B001
import Cloud.Late.Part1020B002
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part1020
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002
theorem exactRows : decode 1020 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 1020) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (batchGood002))
end Part1020
end FifthStrict.CloudLate
