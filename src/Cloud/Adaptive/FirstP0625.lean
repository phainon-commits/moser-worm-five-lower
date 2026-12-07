import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.fifth0View
import Coverage.Historical.Snapshots.firstAdaptiveView
import Cloud.Adaptive.FirstP0625B000
import Cloud.Adaptive.FirstP0625B001
import Cloud.Adaptive.FirstP0625B002
import Cloud.Adaptive.FirstP0625B003
import Cloud.Adaptive.FirstP0625B004
import Cloud.Adaptive.FirstP0625B005
import Cloud.Adaptive.FirstP0625B006
import Cloud.Adaptive.FirstP0625B007
import Cloud.Adaptive.FirstP0625B008
import Cloud.Adaptive.FirstP0625B009
import Cloud.Adaptive.FirstP0625B010
import Cloud.Adaptive.FirstP0625B011
import Cloud.Adaptive.FirstP0625B012
import Cloud.Adaptive.FirstP0625B013

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0625
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs FirstP0625B000.rows ++ (inputs FirstP0625B001.rows ++ (inputs FirstP0625B002.rows ++ (inputs FirstP0625B003.rows ++ (inputs FirstP0625B004.rows ++ (inputs FirstP0625B005.rows ++ (inputs FirstP0625B006.rows ++ (inputs FirstP0625B007.rows ++ (inputs FirstP0625B008.rows ++ (inputs FirstP0625B009.rows ++ (inputs FirstP0625B010.rows ++ (inputs FirstP0625B011.rows ++ (inputs FirstP0625B012.rows ++ (inputs FirstP0625B013.rows ++ ([]))))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table fifth0View 625) (commonBoxes (DirectRoute.table firstAdaptiveView 625) 625 ++ extra) = true := by native_decide
theorem sound : partOK fifth0View firstAdaptiveView 625 :=
  signed_part checked (append_sound (FirstP0625B000.sound) (append_sound (FirstP0625B001.sound) (append_sound (FirstP0625B002.sound) (append_sound (FirstP0625B003.sound) (append_sound (FirstP0625B004.sound) (append_sound (FirstP0625B005.sound) (append_sound (FirstP0625B006.sound) (append_sound (FirstP0625B007.sound) (append_sound (FirstP0625B008.sound) (append_sound (FirstP0625B009.sound) (append_sound (FirstP0625B010.sound) (append_sound (FirstP0625B011.sound) (append_sound (FirstP0625B012.sound) (append_sound (FirstP0625B013.sound) (nil_sound firstAdaptiveView)))))))))))))))
end FifthStrict.CloudAdaptive.FirstP0625
