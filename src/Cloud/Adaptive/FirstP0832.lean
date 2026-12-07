import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.fifth0View
import Coverage.Historical.Snapshots.firstAdaptiveView
import Cloud.Adaptive.FirstP0832B000
import Cloud.Adaptive.FirstP0832B001
import Cloud.Adaptive.FirstP0832B002
import Cloud.Adaptive.FirstP0832B003
import Cloud.Adaptive.FirstP0832B004
import Cloud.Adaptive.FirstP0832B005

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0832
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs FirstP0832B000.rows ++ (inputs FirstP0832B001.rows ++ (inputs FirstP0832B002.rows ++ (inputs FirstP0832B003.rows ++ (inputs FirstP0832B004.rows ++ (inputs FirstP0832B005.rows ++ ([]))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table fifth0View 832) (commonBoxes (DirectRoute.table firstAdaptiveView 832) 832 ++ extra) = true := by native_decide
theorem sound : partOK fifth0View firstAdaptiveView 832 :=
  signed_part checked (append_sound (FirstP0832B000.sound) (append_sound (FirstP0832B001.sound) (append_sound (FirstP0832B002.sound) (append_sound (FirstP0832B003.sound) (append_sound (FirstP0832B004.sound) (append_sound (FirstP0832B005.sound) (nil_sound firstAdaptiveView)))))))
end FifthStrict.CloudAdaptive.FirstP0832
