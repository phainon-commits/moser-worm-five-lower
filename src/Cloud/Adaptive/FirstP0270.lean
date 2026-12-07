import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.fifth0View
import Coverage.Historical.Snapshots.firstAdaptiveView
import Cloud.Adaptive.FirstP0270B000
import Cloud.Adaptive.FirstP0270B001
import Cloud.Adaptive.FirstP0270B002
import Cloud.Adaptive.FirstP0270B003
import Cloud.Adaptive.FirstP0270B004
import Cloud.Adaptive.FirstP0270B005
import Cloud.Adaptive.FirstP0270B006
import Cloud.Adaptive.FirstP0270B007
import Cloud.Adaptive.FirstP0270B008
import Cloud.Adaptive.FirstP0270B009
import Cloud.Adaptive.FirstP0270B010
import Cloud.Adaptive.FirstP0270B011
import Cloud.Adaptive.FirstP0270B012
import Cloud.Adaptive.FirstP0270B013
import Cloud.Adaptive.FirstP0270B014
import Cloud.Adaptive.FirstP0270B015
import Cloud.Adaptive.FirstP0270B016
import Cloud.Adaptive.FirstP0270B017

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0270
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs FirstP0270B000.rows ++ (inputs FirstP0270B001.rows ++ (inputs FirstP0270B002.rows ++ (inputs FirstP0270B003.rows ++ (inputs FirstP0270B004.rows ++ (inputs FirstP0270B005.rows ++ (inputs FirstP0270B006.rows ++ (inputs FirstP0270B007.rows ++ (inputs FirstP0270B008.rows ++ (inputs FirstP0270B009.rows ++ (inputs FirstP0270B010.rows ++ (inputs FirstP0270B011.rows ++ (inputs FirstP0270B012.rows ++ (inputs FirstP0270B013.rows ++ (inputs FirstP0270B014.rows ++ (inputs FirstP0270B015.rows ++ (inputs FirstP0270B016.rows ++ (inputs FirstP0270B017.rows ++ ([]))))))))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table fifth0View 270) (commonBoxes (DirectRoute.table firstAdaptiveView 270) 270 ++ extra) = true := by native_decide
theorem sound : partOK fifth0View firstAdaptiveView 270 :=
  signed_part checked (append_sound (FirstP0270B000.sound) (append_sound (FirstP0270B001.sound) (append_sound (FirstP0270B002.sound) (append_sound (FirstP0270B003.sound) (append_sound (FirstP0270B004.sound) (append_sound (FirstP0270B005.sound) (append_sound (FirstP0270B006.sound) (append_sound (FirstP0270B007.sound) (append_sound (FirstP0270B008.sound) (append_sound (FirstP0270B009.sound) (append_sound (FirstP0270B010.sound) (append_sound (FirstP0270B011.sound) (append_sound (FirstP0270B012.sound) (append_sound (FirstP0270B013.sound) (append_sound (FirstP0270B014.sound) (append_sound (FirstP0270B015.sound) (append_sound (FirstP0270B016.sound) (append_sound (FirstP0270B017.sound) (nil_sound firstAdaptiveView)))))))))))))))))))
end FifthStrict.CloudAdaptive.FirstP0270
