import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0878B000
import Cloud.Adaptive.TailP0878B001
import Cloud.Adaptive.TailP0878B002
import Cloud.Adaptive.TailP0878B003
import Cloud.Adaptive.TailP0878B004
import Cloud.Adaptive.TailP0878B005
import Cloud.Adaptive.TailP0878B006
import Cloud.Adaptive.TailP0878B007
import Cloud.Adaptive.TailP0878B008

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0878
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0878B000.rows ++ (inputs TailP0878B001.rows ++ (inputs TailP0878B002.rows ++ (inputs TailP0878B003.rows ++ (inputs TailP0878B004.rows ++ (inputs TailP0878B005.rows ++ (inputs TailP0878B006.rows ++ (inputs TailP0878B007.rows ++ (inputs TailP0878B008.rows ++ ([])))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 878) (commonBoxes (DirectRoute.table tailAdaptiveView 878) 878 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 878 :=
  signed_part checked (append_sound (TailP0878B000.sound) (append_sound (TailP0878B001.sound) (append_sound (TailP0878B002.sound) (append_sound (TailP0878B003.sound) (append_sound (TailP0878B004.sound) (append_sound (TailP0878B005.sound) (append_sound (TailP0878B006.sound) (append_sound (TailP0878B007.sound) (append_sound (TailP0878B008.sound) (nil_sound tailAdaptiveView))))))))))
end FifthStrict.CloudAdaptive.TailP0878
