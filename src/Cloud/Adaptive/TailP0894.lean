import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0894B000
import Cloud.Adaptive.TailP0894B001
import Cloud.Adaptive.TailP0894B002
import Cloud.Adaptive.TailP0894B003
import Cloud.Adaptive.TailP0894B004
import Cloud.Adaptive.TailP0894B005
import Cloud.Adaptive.TailP0894B006
import Cloud.Adaptive.TailP0894B007
import Cloud.Adaptive.TailP0894B008
import Cloud.Adaptive.TailP0894B009
import Cloud.Adaptive.TailP0894B010
import Cloud.Adaptive.TailP0894B011

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0894
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0894B000.rows ++ (inputs TailP0894B001.rows ++ (inputs TailP0894B002.rows ++ (inputs TailP0894B003.rows ++ (inputs TailP0894B004.rows ++ (inputs TailP0894B005.rows ++ (inputs TailP0894B006.rows ++ (inputs TailP0894B007.rows ++ (inputs TailP0894B008.rows ++ (inputs TailP0894B009.rows ++ (inputs TailP0894B010.rows ++ (inputs TailP0894B011.rows ++ ([]))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 894) (commonBoxes (DirectRoute.table tailAdaptiveView 894) 894 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 894 :=
  signed_part checked (append_sound (TailP0894B000.sound) (append_sound (TailP0894B001.sound) (append_sound (TailP0894B002.sound) (append_sound (TailP0894B003.sound) (append_sound (TailP0894B004.sound) (append_sound (TailP0894B005.sound) (append_sound (TailP0894B006.sound) (append_sound (TailP0894B007.sound) (append_sound (TailP0894B008.sound) (append_sound (TailP0894B009.sound) (append_sound (TailP0894B010.sound) (append_sound (TailP0894B011.sound) (nil_sound tailAdaptiveView)))))))))))))
end FifthStrict.CloudAdaptive.TailP0894
