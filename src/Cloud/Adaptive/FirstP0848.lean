import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.fifth0View
import Coverage.Historical.Snapshots.firstAdaptiveView
import Cloud.Adaptive.FirstP0848B000
import Cloud.Adaptive.FirstP0848B001
import Cloud.Adaptive.FirstP0848B002
import Cloud.Adaptive.FirstP0848B003
import Cloud.Adaptive.FirstP0848B004
import Cloud.Adaptive.FirstP0848B005
import Cloud.Adaptive.FirstP0848B006
import Cloud.Adaptive.FirstP0848B007
import Cloud.Adaptive.FirstP0848B008
import Cloud.Adaptive.FirstP0848B009
import Cloud.Adaptive.FirstP0848B010
import Cloud.Adaptive.FirstP0848B011
import Cloud.Adaptive.FirstP0848B012
import Cloud.Adaptive.FirstP0848B013
import Cloud.Adaptive.FirstP0848B014

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0848
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs FirstP0848B000.rows ++ (inputs FirstP0848B001.rows ++ (inputs FirstP0848B002.rows ++ (inputs FirstP0848B003.rows ++ (inputs FirstP0848B004.rows ++ (inputs FirstP0848B005.rows ++ (inputs FirstP0848B006.rows ++ (inputs FirstP0848B007.rows ++ (inputs FirstP0848B008.rows ++ (inputs FirstP0848B009.rows ++ (inputs FirstP0848B010.rows ++ (inputs FirstP0848B011.rows ++ (inputs FirstP0848B012.rows ++ (inputs FirstP0848B013.rows ++ (inputs FirstP0848B014.rows ++ ([])))))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table fifth0View 848) (commonBoxes (DirectRoute.table firstAdaptiveView 848) 848 ++ extra) = true := by native_decide
theorem sound : partOK fifth0View firstAdaptiveView 848 :=
  signed_part checked (append_sound (FirstP0848B000.sound) (append_sound (FirstP0848B001.sound) (append_sound (FirstP0848B002.sound) (append_sound (FirstP0848B003.sound) (append_sound (FirstP0848B004.sound) (append_sound (FirstP0848B005.sound) (append_sound (FirstP0848B006.sound) (append_sound (FirstP0848B007.sound) (append_sound (FirstP0848B008.sound) (append_sound (FirstP0848B009.sound) (append_sound (FirstP0848B010.sound) (append_sound (FirstP0848B011.sound) (append_sound (FirstP0848B012.sound) (append_sound (FirstP0848B013.sound) (append_sound (FirstP0848B014.sound) (nil_sound firstAdaptiveView))))))))))))))))
end FifthStrict.CloudAdaptive.FirstP0848
