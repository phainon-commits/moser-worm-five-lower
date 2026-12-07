import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0816B000
import Cloud.Adaptive.TailP0816B001
import Cloud.Adaptive.TailP0816B002
import Cloud.Adaptive.TailP0816B003
import Cloud.Adaptive.TailP0816B004
import Cloud.Adaptive.TailP0816B005
import Cloud.Adaptive.TailP0816B006
import Cloud.Adaptive.TailP0816B007
import Cloud.Adaptive.TailP0816B008
import Cloud.Adaptive.TailP0816B009
import Cloud.Adaptive.TailP0816B010
import Cloud.Adaptive.TailP0816B011
import Cloud.Adaptive.TailP0816B012
import Cloud.Adaptive.TailP0816B013

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0816
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0816B000.rows ++ (inputs TailP0816B001.rows ++ (inputs TailP0816B002.rows ++ (inputs TailP0816B003.rows ++ (inputs TailP0816B004.rows ++ (inputs TailP0816B005.rows ++ (inputs TailP0816B006.rows ++ (inputs TailP0816B007.rows ++ (inputs TailP0816B008.rows ++ (inputs TailP0816B009.rows ++ (inputs TailP0816B010.rows ++ (inputs TailP0816B011.rows ++ (inputs TailP0816B012.rows ++ (inputs TailP0816B013.rows ++ ([]))))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 816) (commonBoxes (DirectRoute.table tailAdaptiveView 816) 816 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 816 :=
  signed_part checked (append_sound (TailP0816B000.sound) (append_sound (TailP0816B001.sound) (append_sound (TailP0816B002.sound) (append_sound (TailP0816B003.sound) (append_sound (TailP0816B004.sound) (append_sound (TailP0816B005.sound) (append_sound (TailP0816B006.sound) (append_sound (TailP0816B007.sound) (append_sound (TailP0816B008.sound) (append_sound (TailP0816B009.sound) (append_sound (TailP0816B010.sound) (append_sound (TailP0816B011.sound) (append_sound (TailP0816B012.sound) (append_sound (TailP0816B013.sound) (nil_sound tailAdaptiveView)))))))))))))))
end FifthStrict.CloudAdaptive.TailP0816
