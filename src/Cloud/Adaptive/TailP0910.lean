import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0910B000
import Cloud.Adaptive.TailP0910B001

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0910
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0910B000.rows ++ (inputs TailP0910B001.rows ++ ([]))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 910) (commonBoxes (DirectRoute.table tailAdaptiveView 910) 910 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 910 :=
  signed_part checked (append_sound (TailP0910B000.sound) (append_sound (TailP0910B001.sound) (nil_sound tailAdaptiveView)))
end FifthStrict.CloudAdaptive.TailP0910
