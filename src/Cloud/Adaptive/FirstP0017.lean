import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.fifth0View
import Coverage.Historical.Snapshots.firstAdaptiveView
import Cloud.Adaptive.FirstP0017B000

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0017
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs FirstP0017B000.rows ++ []
theorem checked : Endpoint.boxesCheck (DirectRoute.table fifth0View 17) (commonBoxes (DirectRoute.table firstAdaptiveView 17) 17 ++ extra) = true := by native_decide
theorem sound : partOK fifth0View firstAdaptiveView 17 :=
  signed_part checked (append_sound (FirstP0017B000.sound) (nil_sound firstAdaptiveView))
end FifthStrict.CloudAdaptive.FirstP0017
