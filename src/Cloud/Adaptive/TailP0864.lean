import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0864B000
import Cloud.Adaptive.TailP0864B001
import Cloud.Adaptive.TailP0864B002
import Cloud.Adaptive.TailP0864B003
import Cloud.Adaptive.TailP0864B004
import Cloud.Adaptive.TailP0864B005
import Cloud.Adaptive.TailP0864B006
import Cloud.Adaptive.TailP0864B007
import Cloud.Adaptive.TailP0864B008
import Cloud.Adaptive.TailP0864B009
import Cloud.Adaptive.TailP0864B010
import Cloud.Adaptive.TailP0864B011
import Cloud.Adaptive.TailP0864B012
import Cloud.Adaptive.TailP0864B013
import Cloud.Adaptive.TailP0864B014
import Cloud.Adaptive.TailP0864B015
import Cloud.Adaptive.TailP0864B016

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0864
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0864B000.rows ++ (inputs TailP0864B001.rows ++ (inputs TailP0864B002.rows ++ (inputs TailP0864B003.rows ++ (inputs TailP0864B004.rows ++ (inputs TailP0864B005.rows ++ (inputs TailP0864B006.rows ++ (inputs TailP0864B007.rows ++ (inputs TailP0864B008.rows ++ (inputs TailP0864B009.rows ++ (inputs TailP0864B010.rows ++ (inputs TailP0864B011.rows ++ (inputs TailP0864B012.rows ++ (inputs TailP0864B013.rows ++ (inputs TailP0864B014.rows ++ (inputs TailP0864B015.rows ++ (inputs TailP0864B016.rows ++ ([])))))))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 864) (commonBoxes (DirectRoute.table tailAdaptiveView 864) 864 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 864 :=
  signed_part checked (append_sound (TailP0864B000.sound) (append_sound (TailP0864B001.sound) (append_sound (TailP0864B002.sound) (append_sound (TailP0864B003.sound) (append_sound (TailP0864B004.sound) (append_sound (TailP0864B005.sound) (append_sound (TailP0864B006.sound) (append_sound (TailP0864B007.sound) (append_sound (TailP0864B008.sound) (append_sound (TailP0864B009.sound) (append_sound (TailP0864B010.sound) (append_sound (TailP0864B011.sound) (append_sound (TailP0864B012.sound) (append_sound (TailP0864B013.sound) (append_sound (TailP0864B014.sound) (append_sound (TailP0864B015.sound) (append_sound (TailP0864B016.sound) (nil_sound tailAdaptiveView))))))))))))))))))
end FifthStrict.CloudAdaptive.TailP0864
