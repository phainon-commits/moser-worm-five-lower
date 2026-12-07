import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP1020B000
import Cloud.Adaptive.TailP1020B001
import Cloud.Adaptive.TailP1020B002

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP1020
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP1020B000.rows ++ (inputs TailP1020B001.rows ++ (inputs TailP1020B002.rows ++ ([])))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 1020) (commonBoxes (DirectRoute.table tailAdaptiveView 1020) 1020 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 1020 :=
  signed_part checked (append_sound (TailP1020B000.sound) (append_sound (TailP1020B001.sound) (append_sound (TailP1020B002.sound) (nil_sound tailAdaptiveView))))
end FifthStrict.CloudAdaptive.TailP1020
