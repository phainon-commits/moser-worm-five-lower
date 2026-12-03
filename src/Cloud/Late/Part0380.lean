import Cloud.Late.Part0380Holes
import Cloud.Late.Part0380B000
import Cloud.Late.Part0380B001
import Cloud.Late.Part0380B002
import Cloud.Late.Part0380B003
import Cloud.Late.Part0380B004
import Cloud.Late.Part0380B005
import Cloud.Late.Part0380B006
import Cloud.Late.Part0380B007
import Cloud.Late.Part0380B008
import Cloud.Late.Part0380B009
import Cloud.Late.Part0380B010
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0380
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002 ++ batch003 ++ batch004 ++ batch005 ++ batch006 ++ batch007 ++ batch008 ++ batch009 ++ batch010
theorem exactRows : decode 380 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 380) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (goodAppend (batchGood003) (goodAppend (batchGood004) (goodAppend (batchGood005) (goodAppend (batchGood006) (goodAppend (batchGood007) (goodAppend (batchGood008) (goodAppend (batchGood009) (batchGood010))))))))))
end Part0380
end FifthStrict.CloudLate
