import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.fifth0View
import Coverage.Historical.Snapshots.firstAdaptiveView
import Cloud.Adaptive.FirstP0382B000
import Cloud.Adaptive.FirstP0382B001
import Cloud.Adaptive.FirstP0382B002
import Cloud.Adaptive.FirstP0382B003
import Cloud.Adaptive.FirstP0382B004
import Cloud.Adaptive.FirstP0382B005
import Cloud.Adaptive.FirstP0382B006
import Cloud.Adaptive.FirstP0382B007
import Cloud.Adaptive.FirstP0382B008
import Cloud.Adaptive.FirstP0382B009
import Cloud.Adaptive.FirstP0382B010
import Cloud.Adaptive.FirstP0382B011
import Cloud.Adaptive.FirstP0382B012
import Cloud.Adaptive.FirstP0382B013

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0382
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs FirstP0382B000.rows ++ (inputs FirstP0382B001.rows ++ (inputs FirstP0382B002.rows ++ (inputs FirstP0382B003.rows ++ (inputs FirstP0382B004.rows ++ (inputs FirstP0382B005.rows ++ (inputs FirstP0382B006.rows ++ (inputs FirstP0382B007.rows ++ (inputs FirstP0382B008.rows ++ (inputs FirstP0382B009.rows ++ (inputs FirstP0382B010.rows ++ (inputs FirstP0382B011.rows ++ (inputs FirstP0382B012.rows ++ (inputs FirstP0382B013.rows ++ ([]))))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table fifth0View 382) (commonBoxes (DirectRoute.table firstAdaptiveView 382) 382 ++ extra) = true := by native_decide
theorem sound : partOK fifth0View firstAdaptiveView 382 :=
  signed_part checked (append_sound (FirstP0382B000.sound) (append_sound (FirstP0382B001.sound) (append_sound (FirstP0382B002.sound) (append_sound (FirstP0382B003.sound) (append_sound (FirstP0382B004.sound) (append_sound (FirstP0382B005.sound) (append_sound (FirstP0382B006.sound) (append_sound (FirstP0382B007.sound) (append_sound (FirstP0382B008.sound) (append_sound (FirstP0382B009.sound) (append_sound (FirstP0382B010.sound) (append_sound (FirstP0382B011.sound) (append_sound (FirstP0382B012.sound) (append_sound (FirstP0382B013.sound) (nil_sound firstAdaptiveView)))))))))))))))
end FifthStrict.CloudAdaptive.FirstP0382
