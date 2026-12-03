import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.fifth0View
import Coverage.Historical.Snapshots.firstAdaptiveView
import Cloud.Adaptive.FirstP0775B000

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0775
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs FirstP0775B000.rows ++ []
theorem checked : Endpoint.boxesCheck (DirectRoute.table fifth0View 775) (commonBoxes (DirectRoute.table firstAdaptiveView 775) 775 ++ extra) = true := by native_decide
theorem sound : partOK fifth0View firstAdaptiveView 775 :=
  signed_part checked (append_sound (FirstP0775B000.sound) (nil_sound firstAdaptiveView))
end FifthStrict.CloudAdaptive.FirstP0775
