import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0260B000
import Cloud.Adaptive.TailP0260B001
import Cloud.Adaptive.TailP0260B002
import Cloud.Adaptive.TailP0260B003
import Cloud.Adaptive.TailP0260B004
import Cloud.Adaptive.TailP0260B005
import Cloud.Adaptive.TailP0260B006
import Cloud.Adaptive.TailP0260B007
import Cloud.Adaptive.TailP0260B008

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0260
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0260B000.rows ++ (inputs TailP0260B001.rows ++ (inputs TailP0260B002.rows ++ (inputs TailP0260B003.rows ++ (inputs TailP0260B004.rows ++ (inputs TailP0260B005.rows ++ (inputs TailP0260B006.rows ++ (inputs TailP0260B007.rows ++ (inputs TailP0260B008.rows ++ ([])))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 260) (commonBoxes (DirectRoute.table tailAdaptiveView 260) 260 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 260 :=
  signed_part checked (append_sound (TailP0260B000.sound) (append_sound (TailP0260B001.sound) (append_sound (TailP0260B002.sound) (append_sound (TailP0260B003.sound) (append_sound (TailP0260B004.sound) (append_sound (TailP0260B005.sound) (append_sound (TailP0260B006.sound) (append_sound (TailP0260B007.sound) (append_sound (TailP0260B008.sound) (nil_sound tailAdaptiveView))))))))))
end FifthStrict.CloudAdaptive.TailP0260
