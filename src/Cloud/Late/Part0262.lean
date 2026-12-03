import Cloud.Late.Part0262Holes
import Cloud.Late.Part0262B000
import Cloud.Late.Part0262B001
import Cloud.Late.Part0262B002
import Cloud.Late.Part0262B003
import Cloud.Late.Part0262B004
import Cloud.Late.Part0262B005
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0262
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002 ++ batch003 ++ batch004 ++ batch005
theorem exactRows : decode 262 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 262) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (goodAppend (batchGood003) (goodAppend (batchGood004) (batchGood005)))))
end Part0262
end FifthStrict.CloudLate
