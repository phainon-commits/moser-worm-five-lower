import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.fifth0View
import Coverage.Historical.Snapshots.firstAdaptiveView
import Cloud.Adaptive.FirstP0783B000
import Cloud.Adaptive.FirstP0783B001
import Cloud.Adaptive.FirstP0783B002
import Cloud.Adaptive.FirstP0783B003

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0783
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs FirstP0783B000.rows ++ (inputs FirstP0783B001.rows ++ (inputs FirstP0783B002.rows ++ (inputs FirstP0783B003.rows ++ ([]))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table fifth0View 783) (commonBoxes (DirectRoute.table firstAdaptiveView 783) 783 ++ extra) = true := by native_decide
theorem sound : partOK fifth0View firstAdaptiveView 783 :=
  signed_part checked (append_sound (FirstP0783B000.sound) (append_sound (FirstP0783B001.sound) (append_sound (FirstP0783B002.sound) (append_sound (FirstP0783B003.sound) (nil_sound firstAdaptiveView)))))
end FifthStrict.CloudAdaptive.FirstP0783
