import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0380B000
import Cloud.Adaptive.TailP0380B001
import Cloud.Adaptive.TailP0380B002
import Cloud.Adaptive.TailP0380B003
import Cloud.Adaptive.TailP0380B004
import Cloud.Adaptive.TailP0380B005
import Cloud.Adaptive.TailP0380B006

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0380
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0380B000.rows ++ (inputs TailP0380B001.rows ++ (inputs TailP0380B002.rows ++ (inputs TailP0380B003.rows ++ (inputs TailP0380B004.rows ++ (inputs TailP0380B005.rows ++ (inputs TailP0380B006.rows ++ ([])))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 380) (commonBoxes (DirectRoute.table tailAdaptiveView 380) 380 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 380 :=
  signed_part checked (append_sound (TailP0380B000.sound) (append_sound (TailP0380B001.sound) (append_sound (TailP0380B002.sound) (append_sound (TailP0380B003.sound) (append_sound (TailP0380B004.sound) (append_sound (TailP0380B005.sound) (append_sound (TailP0380B006.sound) (nil_sound tailAdaptiveView))))))))
end FifthStrict.CloudAdaptive.TailP0380
