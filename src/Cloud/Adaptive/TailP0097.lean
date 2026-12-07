import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0097B000
import Cloud.Adaptive.TailP0097B001

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0097
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0097B000.rows ++ (inputs TailP0097B001.rows ++ ([]))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 97) (commonBoxes (DirectRoute.table tailAdaptiveView 97) 97 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 97 :=
  signed_part checked (append_sound (TailP0097B000.sound) (append_sound (TailP0097B001.sound) (nil_sound tailAdaptiveView)))
end FifthStrict.CloudAdaptive.TailP0097
