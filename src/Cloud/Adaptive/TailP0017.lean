import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0017B000
import Cloud.Adaptive.TailP0017B001

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0017
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0017B000.rows ++ (inputs TailP0017B001.rows ++ ([]))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 17) (commonBoxes (DirectRoute.table tailAdaptiveView 17) 17 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 17 :=
  signed_part checked (append_sound (TailP0017B000.sound) (append_sound (TailP0017B001.sound) (nil_sound tailAdaptiveView)))
end FifthStrict.CloudAdaptive.TailP0017
