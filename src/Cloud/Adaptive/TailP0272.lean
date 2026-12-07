import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0272B000
import Cloud.Adaptive.TailP0272B001
import Cloud.Adaptive.TailP0272B002
import Cloud.Adaptive.TailP0272B003
import Cloud.Adaptive.TailP0272B004

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0272
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0272B000.rows ++ (inputs TailP0272B001.rows ++ (inputs TailP0272B002.rows ++ (inputs TailP0272B003.rows ++ (inputs TailP0272B004.rows ++ ([])))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 272) (commonBoxes (DirectRoute.table tailAdaptiveView 272) 272 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 272 :=
  signed_part checked (append_sound (TailP0272B000.sound) (append_sound (TailP0272B001.sound) (append_sound (TailP0272B002.sound) (append_sound (TailP0272B003.sound) (append_sound (TailP0272B004.sound) (nil_sound tailAdaptiveView))))))
end FifthStrict.CloudAdaptive.TailP0272
