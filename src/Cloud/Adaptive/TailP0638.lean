import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0638B000
import Cloud.Adaptive.TailP0638B001
import Cloud.Adaptive.TailP0638B002
import Cloud.Adaptive.TailP0638B003
import Cloud.Adaptive.TailP0638B004
import Cloud.Adaptive.TailP0638B005
import Cloud.Adaptive.TailP0638B006
import Cloud.Adaptive.TailP0638B007
import Cloud.Adaptive.TailP0638B008
import Cloud.Adaptive.TailP0638B009
import Cloud.Adaptive.TailP0638B010
import Cloud.Adaptive.TailP0638B011
import Cloud.Adaptive.TailP0638B012
import Cloud.Adaptive.TailP0638B013
import Cloud.Adaptive.TailP0638B014
import Cloud.Adaptive.TailP0638B015

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0638
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0638B000.rows ++ (inputs TailP0638B001.rows ++ (inputs TailP0638B002.rows ++ (inputs TailP0638B003.rows ++ (inputs TailP0638B004.rows ++ (inputs TailP0638B005.rows ++ (inputs TailP0638B006.rows ++ (inputs TailP0638B007.rows ++ (inputs TailP0638B008.rows ++ (inputs TailP0638B009.rows ++ (inputs TailP0638B010.rows ++ (inputs TailP0638B011.rows ++ (inputs TailP0638B012.rows ++ (inputs TailP0638B013.rows ++ (inputs TailP0638B014.rows ++ (inputs TailP0638B015.rows ++ ([]))))))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 638) (commonBoxes (DirectRoute.table tailAdaptiveView 638) 638 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 638 :=
  signed_part checked (append_sound (TailP0638B000.sound) (append_sound (TailP0638B001.sound) (append_sound (TailP0638B002.sound) (append_sound (TailP0638B003.sound) (append_sound (TailP0638B004.sound) (append_sound (TailP0638B005.sound) (append_sound (TailP0638B006.sound) (append_sound (TailP0638B007.sound) (append_sound (TailP0638B008.sound) (append_sound (TailP0638B009.sound) (append_sound (TailP0638B010.sound) (append_sound (TailP0638B011.sound) (append_sound (TailP0638B012.sound) (append_sound (TailP0638B013.sound) (append_sound (TailP0638B014.sound) (append_sound (TailP0638B015.sound) (nil_sound tailAdaptiveView)))))))))))))))))
end FifthStrict.CloudAdaptive.TailP0638
