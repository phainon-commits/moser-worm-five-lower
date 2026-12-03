import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.fifth0View
import Coverage.Historical.Snapshots.firstAdaptiveView
import Cloud.Adaptive.FirstP0529B000

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0529
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs FirstP0529B000.rows ++ []
theorem checked : Endpoint.boxesCheck (DirectRoute.table fifth0View 529) (commonBoxes (DirectRoute.table firstAdaptiveView 529) 529 ++ extra) = true := by native_decide
theorem sound : partOK fifth0View firstAdaptiveView 529 :=
  signed_part checked (append_sound (FirstP0529B000.sound) (nil_sound firstAdaptiveView))
end FifthStrict.CloudAdaptive.FirstP0529
