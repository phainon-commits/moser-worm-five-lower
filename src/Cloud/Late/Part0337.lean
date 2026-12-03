import Cloud.Late.Part0337Holes
import Cloud.Late.Part0337B000
import Cloud.Late.Part0337B001
import Cloud.Late.Part0337B002
import Cloud.Late.Part0337B003
import Cloud.Late.Part0337B004
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0337
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002 ++ batch003 ++ batch004
theorem exactRows : decode 337 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 337) := by
  rw [exactRows]
  exact goodAppend (batchGood000 stop) (goodAppend (batchGood001 stop) (goodAppend (batchGood002 stop) (goodAppend (batchGood003 stop) (batchGood004 stop))))
end Part0337
end FifthStrict.CloudLate
