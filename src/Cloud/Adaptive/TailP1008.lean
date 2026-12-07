import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP1008B000
import Cloud.Adaptive.TailP1008B001
import Cloud.Adaptive.TailP1008B002
import Cloud.Adaptive.TailP1008B003
import Cloud.Adaptive.TailP1008B004
import Cloud.Adaptive.TailP1008B005
import Cloud.Adaptive.TailP1008B006
import Cloud.Adaptive.TailP1008B007

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP1008
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP1008B000.rows ++ (inputs TailP1008B001.rows ++ (inputs TailP1008B002.rows ++ (inputs TailP1008B003.rows ++ (inputs TailP1008B004.rows ++ (inputs TailP1008B005.rows ++ (inputs TailP1008B006.rows ++ (inputs TailP1008B007.rows ++ ([]))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 1008) (commonBoxes (DirectRoute.table tailAdaptiveView 1008) 1008 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 1008 :=
  signed_part checked (append_sound (TailP1008B000.sound) (append_sound (TailP1008B001.sound) (append_sound (TailP1008B002.sound) (append_sound (TailP1008B003.sound) (append_sound (TailP1008B004.sound) (append_sound (TailP1008B005.sound) (append_sound (TailP1008B006.sound) (append_sound (TailP1008B007.sound) (nil_sound tailAdaptiveView)))))))))
end FifthStrict.CloudAdaptive.TailP1008
