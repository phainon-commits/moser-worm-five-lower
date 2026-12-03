import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.fifth0View
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0757
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := []
theorem checked : Endpoint.boxesCheck (DirectRoute.table fifth0View 757) (commonBoxes (DirectRoute.table firstAdaptiveView 757) 757 ++ extra) = true := by native_decide
theorem sound : partOK fifth0View firstAdaptiveView 757 :=
  signed_part checked (nil_sound firstAdaptiveView)
end FifthStrict.CloudAdaptive.FirstP0757
