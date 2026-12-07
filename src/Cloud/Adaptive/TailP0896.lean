import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0896B000
import Cloud.Adaptive.TailP0896B001
import Cloud.Adaptive.TailP0896B002
import Cloud.Adaptive.TailP0896B003
import Cloud.Adaptive.TailP0896B004
import Cloud.Adaptive.TailP0896B005
import Cloud.Adaptive.TailP0896B006
import Cloud.Adaptive.TailP0896B007

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0896
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0896B000.rows ++ (inputs TailP0896B001.rows ++ (inputs TailP0896B002.rows ++ (inputs TailP0896B003.rows ++ (inputs TailP0896B004.rows ++ (inputs TailP0896B005.rows ++ (inputs TailP0896B006.rows ++ (inputs TailP0896B007.rows ++ ([]))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 896) (commonBoxes (DirectRoute.table tailAdaptiveView 896) 896 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 896 :=
  signed_part checked (append_sound (TailP0896B000.sound) (append_sound (TailP0896B001.sound) (append_sound (TailP0896B002.sound) (append_sound (TailP0896B003.sound) (append_sound (TailP0896B004.sound) (append_sound (TailP0896B005.sound) (append_sound (TailP0896B006.sound) (append_sound (TailP0896B007.sound) (nil_sound tailAdaptiveView)))))))))
end FifthStrict.CloudAdaptive.TailP0896
