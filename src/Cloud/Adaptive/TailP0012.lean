import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0012B000
import Cloud.Adaptive.TailP0012B001

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0012
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0012B000.rows ++ (inputs TailP0012B001.rows ++ ([]))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 12) (commonBoxes (DirectRoute.table tailAdaptiveView 12) 12 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 12 :=
  signed_part checked (append_sound (TailP0012B000.sound) (append_sound (TailP0012B001.sound) (nil_sound tailAdaptiveView)))
end FifthStrict.CloudAdaptive.TailP0012
