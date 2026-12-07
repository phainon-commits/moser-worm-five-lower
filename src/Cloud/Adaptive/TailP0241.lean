import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0241B000
import Cloud.Adaptive.TailP0241B001
import Cloud.Adaptive.TailP0241B002
import Cloud.Adaptive.TailP0241B003
import Cloud.Adaptive.TailP0241B004

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0241
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0241B000.rows ++ (inputs TailP0241B001.rows ++ (inputs TailP0241B002.rows ++ (inputs TailP0241B003.rows ++ (inputs TailP0241B004.rows ++ ([])))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 241) (commonBoxes (DirectRoute.table tailAdaptiveView 241) 241 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 241 :=
  signed_part checked (append_sound (TailP0241B000.sound) (append_sound (TailP0241B001.sound) (append_sound (TailP0241B002.sound) (append_sound (TailP0241B003.sound) (append_sound (TailP0241B004.sound) (nil_sound tailAdaptiveView))))))
end FifthStrict.CloudAdaptive.TailP0241
