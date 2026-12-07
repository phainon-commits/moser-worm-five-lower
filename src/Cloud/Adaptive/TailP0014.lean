import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0014B000
import Cloud.Adaptive.TailP0014B001

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0014
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0014B000.rows ++ (inputs TailP0014B001.rows ++ ([]))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 14) (commonBoxes (DirectRoute.table tailAdaptiveView 14) 14 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 14 :=
  signed_part checked (append_sound (TailP0014B000.sound) (append_sound (TailP0014B001.sound) (nil_sound tailAdaptiveView)))
end FifthStrict.CloudAdaptive.TailP0014
