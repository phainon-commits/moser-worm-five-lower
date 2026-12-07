import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0414B000
import Cloud.Adaptive.TailP0414B001
import Cloud.Adaptive.TailP0414B002
import Cloud.Adaptive.TailP0414B003
import Cloud.Adaptive.TailP0414B004
import Cloud.Adaptive.TailP0414B005
import Cloud.Adaptive.TailP0414B006
import Cloud.Adaptive.TailP0414B007

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0414
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0414B000.rows ++ (inputs TailP0414B001.rows ++ (inputs TailP0414B002.rows ++ (inputs TailP0414B003.rows ++ (inputs TailP0414B004.rows ++ (inputs TailP0414B005.rows ++ (inputs TailP0414B006.rows ++ (inputs TailP0414B007.rows ++ ([]))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 414) (commonBoxes (DirectRoute.table tailAdaptiveView 414) 414 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 414 :=
  signed_part checked (append_sound (TailP0414B000.sound) (append_sound (TailP0414B001.sound) (append_sound (TailP0414B002.sound) (append_sound (TailP0414B003.sound) (append_sound (TailP0414B004.sound) (append_sound (TailP0414B005.sound) (append_sound (TailP0414B006.sound) (append_sound (TailP0414B007.sound) (nil_sound tailAdaptiveView)))))))))
end FifthStrict.CloudAdaptive.TailP0414
