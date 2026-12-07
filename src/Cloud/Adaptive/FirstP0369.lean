import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.fifth0View
import Coverage.Historical.Snapshots.firstAdaptiveView
import Cloud.Adaptive.FirstP0369B000
import Cloud.Adaptive.FirstP0369B001
import Cloud.Adaptive.FirstP0369B002
import Cloud.Adaptive.FirstP0369B003
import Cloud.Adaptive.FirstP0369B004
import Cloud.Adaptive.FirstP0369B005
import Cloud.Adaptive.FirstP0369B006
import Cloud.Adaptive.FirstP0369B007

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0369
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs FirstP0369B000.rows ++ (inputs FirstP0369B001.rows ++ (inputs FirstP0369B002.rows ++ (inputs FirstP0369B003.rows ++ (inputs FirstP0369B004.rows ++ (inputs FirstP0369B005.rows ++ (inputs FirstP0369B006.rows ++ (inputs FirstP0369B007.rows ++ ([]))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table fifth0View 369) (commonBoxes (DirectRoute.table firstAdaptiveView 369) 369 ++ extra) = true := by native_decide
theorem sound : partOK fifth0View firstAdaptiveView 369 :=
  signed_part checked (append_sound (FirstP0369B000.sound) (append_sound (FirstP0369B001.sound) (append_sound (FirstP0369B002.sound) (append_sound (FirstP0369B003.sound) (append_sound (FirstP0369B004.sound) (append_sound (FirstP0369B005.sound) (append_sound (FirstP0369B006.sound) (append_sound (FirstP0369B007.sound) (nil_sound firstAdaptiveView)))))))))
end FifthStrict.CloudAdaptive.FirstP0369
