import Cloud.Late.Part0752Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0752
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := []
theorem exactRows : decode 752 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 752) := by
  rw [exactRows]
  exact goodNil
end Part0752
end FifthStrict.CloudLate
