import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.fifth0View
import Coverage.Historical.Snapshots.firstAdaptiveView
import Cloud.Adaptive.FirstP0784B000
import Cloud.Adaptive.FirstP0784B001
import Cloud.Adaptive.FirstP0784B002
import Cloud.Adaptive.FirstP0784B003
import Cloud.Adaptive.FirstP0784B004
import Cloud.Adaptive.FirstP0784B005
import Cloud.Adaptive.FirstP0784B006
import Cloud.Adaptive.FirstP0784B007
import Cloud.Adaptive.FirstP0784B008
import Cloud.Adaptive.FirstP0784B009
import Cloud.Adaptive.FirstP0784B010
import Cloud.Adaptive.FirstP0784B011

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0784
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs FirstP0784B000.rows ++ (inputs FirstP0784B001.rows ++ (inputs FirstP0784B002.rows ++ (inputs FirstP0784B003.rows ++ (inputs FirstP0784B004.rows ++ (inputs FirstP0784B005.rows ++ (inputs FirstP0784B006.rows ++ (inputs FirstP0784B007.rows ++ (inputs FirstP0784B008.rows ++ (inputs FirstP0784B009.rows ++ (inputs FirstP0784B010.rows ++ (inputs FirstP0784B011.rows ++ ([]))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table fifth0View 784) (commonBoxes (DirectRoute.table firstAdaptiveView 784) 784 ++ extra) = true := by native_decide
theorem sound : partOK fifth0View firstAdaptiveView 784 :=
  signed_part checked (append_sound (FirstP0784B000.sound) (append_sound (FirstP0784B001.sound) (append_sound (FirstP0784B002.sound) (append_sound (FirstP0784B003.sound) (append_sound (FirstP0784B004.sound) (append_sound (FirstP0784B005.sound) (append_sound (FirstP0784B006.sound) (append_sound (FirstP0784B007.sound) (append_sound (FirstP0784B008.sound) (append_sound (FirstP0784B009.sound) (append_sound (FirstP0784B010.sound) (append_sound (FirstP0784B011.sound) (nil_sound firstAdaptiveView)))))))))))))
end FifthStrict.CloudAdaptive.FirstP0784
