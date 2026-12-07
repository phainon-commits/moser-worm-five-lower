import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.fifth0View
import Coverage.Historical.Snapshots.firstAdaptiveView
import Cloud.Adaptive.FirstP0527B000
import Cloud.Adaptive.FirstP0527B001
import Cloud.Adaptive.FirstP0527B002
import Cloud.Adaptive.FirstP0527B003
import Cloud.Adaptive.FirstP0527B004

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0527
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs FirstP0527B000.rows ++ (inputs FirstP0527B001.rows ++ (inputs FirstP0527B002.rows ++ (inputs FirstP0527B003.rows ++ (inputs FirstP0527B004.rows ++ ([])))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table fifth0View 527) (commonBoxes (DirectRoute.table firstAdaptiveView 527) 527 ++ extra) = true := by native_decide
theorem sound : partOK fifth0View firstAdaptiveView 527 :=
  signed_part checked (append_sound (FirstP0527B000.sound) (append_sound (FirstP0527B001.sound) (append_sound (FirstP0527B002.sound) (append_sound (FirstP0527B003.sound) (append_sound (FirstP0527B004.sound) (nil_sound firstAdaptiveView))))))
end FifthStrict.CloudAdaptive.FirstP0527
