import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0065B000
import Cloud.Adaptive.TailP0065B001

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0065
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0065B000.rows ++ (inputs TailP0065B001.rows ++ ([]))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 65) (commonBoxes (DirectRoute.table tailAdaptiveView 65) 65 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 65 :=
  signed_part checked (append_sound (TailP0065B000.sound) (append_sound (TailP0065B001.sound) (nil_sound tailAdaptiveView)))
end FifthStrict.CloudAdaptive.TailP0065
