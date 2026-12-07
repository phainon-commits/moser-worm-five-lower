import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0737B000
import Cloud.Adaptive.TailP0737B001
import Cloud.Adaptive.TailP0737B002
import Cloud.Adaptive.TailP0737B003
import Cloud.Adaptive.TailP0737B004
import Cloud.Adaptive.TailP0737B005
import Cloud.Adaptive.TailP0737B006
import Cloud.Adaptive.TailP0737B007
import Cloud.Adaptive.TailP0737B008
import Cloud.Adaptive.TailP0737B009
import Cloud.Adaptive.TailP0737B010
import Cloud.Adaptive.TailP0737B011
import Cloud.Adaptive.TailP0737B012

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0737
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0737B000.rows ++ (inputs TailP0737B001.rows ++ (inputs TailP0737B002.rows ++ (inputs TailP0737B003.rows ++ (inputs TailP0737B004.rows ++ (inputs TailP0737B005.rows ++ (inputs TailP0737B006.rows ++ (inputs TailP0737B007.rows ++ (inputs TailP0737B008.rows ++ (inputs TailP0737B009.rows ++ (inputs TailP0737B010.rows ++ (inputs TailP0737B011.rows ++ (inputs TailP0737B012.rows ++ ([])))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 737) (commonBoxes (DirectRoute.table tailAdaptiveView 737) 737 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 737 :=
  signed_part checked (append_sound (TailP0737B000.sound) (append_sound (TailP0737B001.sound) (append_sound (TailP0737B002.sound) (append_sound (TailP0737B003.sound) (append_sound (TailP0737B004.sound) (append_sound (TailP0737B005.sound) (append_sound (TailP0737B006.sound) (append_sound (TailP0737B007.sound) (append_sound (TailP0737B008.sound) (append_sound (TailP0737B009.sound) (append_sound (TailP0737B010.sound) (append_sound (TailP0737B011.sound) (append_sound (TailP0737B012.sound) (nil_sound tailAdaptiveView))))))))))))))
end FifthStrict.CloudAdaptive.TailP0737
