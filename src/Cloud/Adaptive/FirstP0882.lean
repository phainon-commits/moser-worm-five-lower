import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.fifth0View
import Coverage.Historical.Snapshots.firstAdaptiveView
import Cloud.Adaptive.FirstP0882B000
import Cloud.Adaptive.FirstP0882B001
import Cloud.Adaptive.FirstP0882B002

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0882
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs FirstP0882B000.rows ++ (inputs FirstP0882B001.rows ++ (inputs FirstP0882B002.rows ++ ([])))
theorem checked : Endpoint.boxesCheck (DirectRoute.table fifth0View 882) (commonBoxes (DirectRoute.table firstAdaptiveView 882) 882 ++ extra) = true := by native_decide
theorem sound : partOK fifth0View firstAdaptiveView 882 :=
  signed_part checked (append_sound (FirstP0882B000.sound) (append_sound (FirstP0882B001.sound) (append_sound (FirstP0882B002.sound) (nil_sound firstAdaptiveView))))
end FifthStrict.CloudAdaptive.FirstP0882
