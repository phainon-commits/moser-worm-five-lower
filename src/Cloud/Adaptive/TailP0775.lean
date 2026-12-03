import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0775B000

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0775
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0775B000.rows ++ []
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 775) (commonBoxes (DirectRoute.table tailAdaptiveView 775) 775 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 775 :=
  signed_part checked (append_sound (TailP0775B000.sound) (nil_sound tailAdaptiveView))
end FifthStrict.CloudAdaptive.TailP0775
