import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.fifth0View
import Coverage.Historical.Snapshots.firstAdaptiveView
import Cloud.Adaptive.FirstP0113B000
import Cloud.Adaptive.FirstP0113B001
import Cloud.Adaptive.FirstP0113B002
import Cloud.Adaptive.FirstP0113B003
import Cloud.Adaptive.FirstP0113B004
import Cloud.Adaptive.FirstP0113B005
import Cloud.Adaptive.FirstP0113B006
import Cloud.Adaptive.FirstP0113B007
import Cloud.Adaptive.FirstP0113B008
import Cloud.Adaptive.FirstP0113B009
import Cloud.Adaptive.FirstP0113B010

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0113
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs FirstP0113B000.rows ++ (inputs FirstP0113B001.rows ++ (inputs FirstP0113B002.rows ++ (inputs FirstP0113B003.rows ++ (inputs FirstP0113B004.rows ++ (inputs FirstP0113B005.rows ++ (inputs FirstP0113B006.rows ++ (inputs FirstP0113B007.rows ++ (inputs FirstP0113B008.rows ++ (inputs FirstP0113B009.rows ++ (inputs FirstP0113B010.rows ++ ([])))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table fifth0View 113) (commonBoxes (DirectRoute.table firstAdaptiveView 113) 113 ++ extra) = true := by native_decide
theorem sound : partOK fifth0View firstAdaptiveView 113 :=
  signed_part checked (append_sound (FirstP0113B000.sound) (append_sound (FirstP0113B001.sound) (append_sound (FirstP0113B002.sound) (append_sound (FirstP0113B003.sound) (append_sound (FirstP0113B004.sound) (append_sound (FirstP0113B005.sound) (append_sound (FirstP0113B006.sound) (append_sound (FirstP0113B007.sound) (append_sound (FirstP0113B008.sound) (append_sound (FirstP0113B009.sound) (append_sound (FirstP0113B010.sound) (nil_sound firstAdaptiveView))))))))))))
end FifthStrict.CloudAdaptive.FirstP0113
