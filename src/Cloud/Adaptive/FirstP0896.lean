import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.fifth0View
import Coverage.Historical.Snapshots.firstAdaptiveView
import Cloud.Adaptive.FirstP0896B000
import Cloud.Adaptive.FirstP0896B001

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0896
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs FirstP0896B000.rows ++ (inputs FirstP0896B001.rows ++ ([]))
theorem checked : Endpoint.boxesCheck (DirectRoute.table fifth0View 896) (commonBoxes (DirectRoute.table firstAdaptiveView 896) 896 ++ extra) = true := by native_decide
theorem sound : partOK fifth0View firstAdaptiveView 896 :=
  signed_part checked (append_sound (FirstP0896B000.sound) (append_sound (FirstP0896B001.sound) (nil_sound firstAdaptiveView)))
end FifthStrict.CloudAdaptive.FirstP0896
