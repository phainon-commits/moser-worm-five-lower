import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0525B000
import Cloud.Adaptive.TailP0525B001
import Cloud.Adaptive.TailP0525B002
import Cloud.Adaptive.TailP0525B003
import Cloud.Adaptive.TailP0525B004
import Cloud.Adaptive.TailP0525B005
import Cloud.Adaptive.TailP0525B006
import Cloud.Adaptive.TailP0525B007
import Cloud.Adaptive.TailP0525B008
import Cloud.Adaptive.TailP0525B009

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0525
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0525B000.rows ++ (inputs TailP0525B001.rows ++ (inputs TailP0525B002.rows ++ (inputs TailP0525B003.rows ++ (inputs TailP0525B004.rows ++ (inputs TailP0525B005.rows ++ (inputs TailP0525B006.rows ++ (inputs TailP0525B007.rows ++ (inputs TailP0525B008.rows ++ (inputs TailP0525B009.rows ++ ([]))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 525) (commonBoxes (DirectRoute.table tailAdaptiveView 525) 525 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 525 :=
  signed_part checked (append_sound (TailP0525B000.sound) (append_sound (TailP0525B001.sound) (append_sound (TailP0525B002.sound) (append_sound (TailP0525B003.sound) (append_sound (TailP0525B004.sound) (append_sound (TailP0525B005.sound) (append_sound (TailP0525B006.sound) (append_sound (TailP0525B007.sound) (append_sound (TailP0525B008.sound) (append_sound (TailP0525B009.sound) (nil_sound tailAdaptiveView)))))))))))
end FifthStrict.CloudAdaptive.TailP0525
