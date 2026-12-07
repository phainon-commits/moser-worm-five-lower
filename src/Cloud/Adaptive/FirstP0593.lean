import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.fifth0View
import Coverage.Historical.Snapshots.firstAdaptiveView
import Cloud.Adaptive.FirstP0593B000
import Cloud.Adaptive.FirstP0593B001
import Cloud.Adaptive.FirstP0593B002
import Cloud.Adaptive.FirstP0593B003
import Cloud.Adaptive.FirstP0593B004
import Cloud.Adaptive.FirstP0593B005
import Cloud.Adaptive.FirstP0593B006
import Cloud.Adaptive.FirstP0593B007
import Cloud.Adaptive.FirstP0593B008
import Cloud.Adaptive.FirstP0593B009
import Cloud.Adaptive.FirstP0593B010

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0593
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs FirstP0593B000.rows ++ (inputs FirstP0593B001.rows ++ (inputs FirstP0593B002.rows ++ (inputs FirstP0593B003.rows ++ (inputs FirstP0593B004.rows ++ (inputs FirstP0593B005.rows ++ (inputs FirstP0593B006.rows ++ (inputs FirstP0593B007.rows ++ (inputs FirstP0593B008.rows ++ (inputs FirstP0593B009.rows ++ (inputs FirstP0593B010.rows ++ ([])))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table fifth0View 593) (commonBoxes (DirectRoute.table firstAdaptiveView 593) 593 ++ extra) = true := by native_decide
theorem sound : partOK fifth0View firstAdaptiveView 593 :=
  signed_part checked (append_sound (FirstP0593B000.sound) (append_sound (FirstP0593B001.sound) (append_sound (FirstP0593B002.sound) (append_sound (FirstP0593B003.sound) (append_sound (FirstP0593B004.sound) (append_sound (FirstP0593B005.sound) (append_sound (FirstP0593B006.sound) (append_sound (FirstP0593B007.sound) (append_sound (FirstP0593B008.sound) (append_sound (FirstP0593B009.sound) (append_sound (FirstP0593B010.sound) (nil_sound firstAdaptiveView))))))))))))
end FifthStrict.CloudAdaptive.FirstP0593
