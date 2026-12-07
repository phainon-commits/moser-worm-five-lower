import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0523B000
import Cloud.Adaptive.TailP0523B001
import Cloud.Adaptive.TailP0523B002
import Cloud.Adaptive.TailP0523B003
import Cloud.Adaptive.TailP0523B004

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0523
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0523B000.rows ++ (inputs TailP0523B001.rows ++ (inputs TailP0523B002.rows ++ (inputs TailP0523B003.rows ++ (inputs TailP0523B004.rows ++ ([])))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 523) (commonBoxes (DirectRoute.table tailAdaptiveView 523) 523 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 523 :=
  signed_part checked (append_sound (TailP0523B000.sound) (append_sound (TailP0523B001.sound) (append_sound (TailP0523B002.sound) (append_sound (TailP0523B003.sound) (append_sound (TailP0523B004.sound) (nil_sound tailAdaptiveView))))))
end FifthStrict.CloudAdaptive.TailP0523
