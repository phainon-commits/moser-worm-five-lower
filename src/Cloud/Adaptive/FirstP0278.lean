import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.fifth0View
import Coverage.Historical.Snapshots.firstAdaptiveView
import Cloud.Adaptive.FirstP0278B000

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0278
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs FirstP0278B000.rows ++ []
theorem checked : Endpoint.boxesCheck (DirectRoute.table fifth0View 278) (commonBoxes (DirectRoute.table firstAdaptiveView 278) 278 ++ extra) = true := by native_decide
theorem sound : partOK fifth0View firstAdaptiveView 278 :=
  signed_part checked (append_sound (FirstP0278B000.sound) (nil_sound firstAdaptiveView))
end FifthStrict.CloudAdaptive.FirstP0278
