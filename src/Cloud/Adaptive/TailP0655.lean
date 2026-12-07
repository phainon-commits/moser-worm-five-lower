import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0655B000
import Cloud.Adaptive.TailP0655B001
import Cloud.Adaptive.TailP0655B002
import Cloud.Adaptive.TailP0655B003
import Cloud.Adaptive.TailP0655B004
import Cloud.Adaptive.TailP0655B005
import Cloud.Adaptive.TailP0655B006

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0655
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0655B000.rows ++ (inputs TailP0655B001.rows ++ (inputs TailP0655B002.rows ++ (inputs TailP0655B003.rows ++ (inputs TailP0655B004.rows ++ (inputs TailP0655B005.rows ++ (inputs TailP0655B006.rows ++ ([])))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 655) (commonBoxes (DirectRoute.table tailAdaptiveView 655) 655 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 655 :=
  signed_part checked (append_sound (TailP0655B000.sound) (append_sound (TailP0655B001.sound) (append_sound (TailP0655B002.sound) (append_sound (TailP0655B003.sound) (append_sound (TailP0655B004.sound) (append_sound (TailP0655B005.sound) (append_sound (TailP0655B006.sound) (nil_sound tailAdaptiveView))))))))
end FifthStrict.CloudAdaptive.TailP0655
