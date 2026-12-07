import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0318B000
import Cloud.Adaptive.TailP0318B001
import Cloud.Adaptive.TailP0318B002
import Cloud.Adaptive.TailP0318B003

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0318
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0318B000.rows ++ (inputs TailP0318B001.rows ++ (inputs TailP0318B002.rows ++ (inputs TailP0318B003.rows ++ ([]))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 318) (commonBoxes (DirectRoute.table tailAdaptiveView 318) 318 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 318 :=
  signed_part checked (append_sound (TailP0318B000.sound) (append_sound (TailP0318B001.sound) (append_sound (TailP0318B002.sound) (append_sound (TailP0318B003.sound) (nil_sound tailAdaptiveView)))))
end FifthStrict.CloudAdaptive.TailP0318
