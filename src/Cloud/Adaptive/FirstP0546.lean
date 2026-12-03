import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.fifth0View
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0546
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := []
theorem checked : Endpoint.boxesCheck (DirectRoute.table fifth0View 546) (commonBoxes (DirectRoute.table firstAdaptiveView 546) 546 ++ extra) = true := by native_decide
theorem sound : partOK fifth0View firstAdaptiveView 546 :=
  signed_part checked (nil_sound firstAdaptiveView)
end FifthStrict.CloudAdaptive.FirstP0546
