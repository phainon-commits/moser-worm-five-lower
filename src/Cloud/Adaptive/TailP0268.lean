import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0268B000
import Cloud.Adaptive.TailP0268B001
import Cloud.Adaptive.TailP0268B002
import Cloud.Adaptive.TailP0268B003
import Cloud.Adaptive.TailP0268B004
import Cloud.Adaptive.TailP0268B005
import Cloud.Adaptive.TailP0268B006
import Cloud.Adaptive.TailP0268B007
import Cloud.Adaptive.TailP0268B008
import Cloud.Adaptive.TailP0268B009

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0268
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0268B000.rows ++ (inputs TailP0268B001.rows ++ (inputs TailP0268B002.rows ++ (inputs TailP0268B003.rows ++ (inputs TailP0268B004.rows ++ (inputs TailP0268B005.rows ++ (inputs TailP0268B006.rows ++ (inputs TailP0268B007.rows ++ (inputs TailP0268B008.rows ++ (inputs TailP0268B009.rows ++ ([]))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 268) (commonBoxes (DirectRoute.table tailAdaptiveView 268) 268 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 268 :=
  signed_part checked (append_sound (TailP0268B000.sound) (append_sound (TailP0268B001.sound) (append_sound (TailP0268B002.sound) (append_sound (TailP0268B003.sound) (append_sound (TailP0268B004.sound) (append_sound (TailP0268B005.sound) (append_sound (TailP0268B006.sound) (append_sound (TailP0268B007.sound) (append_sound (TailP0268B008.sound) (append_sound (TailP0268B009.sound) (nil_sound tailAdaptiveView)))))))))))
end FifthStrict.CloudAdaptive.TailP0268
