import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.fifth0View
import Coverage.Historical.Snapshots.firstAdaptiveView
import Cloud.Adaptive.FirstP0513B000
import Cloud.Adaptive.FirstP0513B001
import Cloud.Adaptive.FirstP0513B002
import Cloud.Adaptive.FirstP0513B003
import Cloud.Adaptive.FirstP0513B004
import Cloud.Adaptive.FirstP0513B005
import Cloud.Adaptive.FirstP0513B006
import Cloud.Adaptive.FirstP0513B007
import Cloud.Adaptive.FirstP0513B008
import Cloud.Adaptive.FirstP0513B009
import Cloud.Adaptive.FirstP0513B010
import Cloud.Adaptive.FirstP0513B011
import Cloud.Adaptive.FirstP0513B012
import Cloud.Adaptive.FirstP0513B013
import Cloud.Adaptive.FirstP0513B014
import Cloud.Adaptive.FirstP0513B015
import Cloud.Adaptive.FirstP0513B016
import Cloud.Adaptive.FirstP0513B017

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0513
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs FirstP0513B000.rows ++ (inputs FirstP0513B001.rows ++ (inputs FirstP0513B002.rows ++ (inputs FirstP0513B003.rows ++ (inputs FirstP0513B004.rows ++ (inputs FirstP0513B005.rows ++ (inputs FirstP0513B006.rows ++ (inputs FirstP0513B007.rows ++ (inputs FirstP0513B008.rows ++ (inputs FirstP0513B009.rows ++ (inputs FirstP0513B010.rows ++ (inputs FirstP0513B011.rows ++ (inputs FirstP0513B012.rows ++ (inputs FirstP0513B013.rows ++ (inputs FirstP0513B014.rows ++ (inputs FirstP0513B015.rows ++ (inputs FirstP0513B016.rows ++ (inputs FirstP0513B017.rows ++ ([]))))))))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table fifth0View 513) (commonBoxes (DirectRoute.table firstAdaptiveView 513) 513 ++ extra) = true := by native_decide
theorem sound : partOK fifth0View firstAdaptiveView 513 :=
  signed_part checked (append_sound (FirstP0513B000.sound) (append_sound (FirstP0513B001.sound) (append_sound (FirstP0513B002.sound) (append_sound (FirstP0513B003.sound) (append_sound (FirstP0513B004.sound) (append_sound (FirstP0513B005.sound) (append_sound (FirstP0513B006.sound) (append_sound (FirstP0513B007.sound) (append_sound (FirstP0513B008.sound) (append_sound (FirstP0513B009.sound) (append_sound (FirstP0513B010.sound) (append_sound (FirstP0513B011.sound) (append_sound (FirstP0513B012.sound) (append_sound (FirstP0513B013.sound) (append_sound (FirstP0513B014.sound) (append_sound (FirstP0513B015.sound) (append_sound (FirstP0513B016.sound) (append_sound (FirstP0513B017.sound) (nil_sound firstAdaptiveView)))))))))))))))))))
end FifthStrict.CloudAdaptive.FirstP0513
