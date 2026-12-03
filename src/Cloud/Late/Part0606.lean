import Cloud.Late.Part0606Holes
import Cloud.Late.Part0606B000
import Cloud.Late.Part0606B001
import Cloud.Late.Part0606B002
import Cloud.Late.Part0606B003
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0606
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002 ++ batch003
theorem exactRows : decode 606 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 606) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (batchGood003)))
end Part0606
end FifthStrict.CloudLate
