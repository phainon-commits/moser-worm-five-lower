import Cloud.Late.Part0258Holes
import Cloud.Late.Part0258B000
import Cloud.Late.Part0258B001
import Cloud.Late.Part0258B002
import Cloud.Late.Part0258B003
import Cloud.Late.Part0258B004
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0258
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002 ++ batch003 ++ batch004
theorem exactRows : decode 258 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 258) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (goodAppend (batchGood003) (batchGood004))))
end Part0258
end FifthStrict.CloudLate
