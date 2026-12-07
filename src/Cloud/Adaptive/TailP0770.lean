import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0770B000
import Cloud.Adaptive.TailP0770B001
import Cloud.Adaptive.TailP0770B002
import Cloud.Adaptive.TailP0770B003
import Cloud.Adaptive.TailP0770B004
import Cloud.Adaptive.TailP0770B005
import Cloud.Adaptive.TailP0770B006
import Cloud.Adaptive.TailP0770B007
import Cloud.Adaptive.TailP0770B008
import Cloud.Adaptive.TailP0770B009
import Cloud.Adaptive.TailP0770B010
import Cloud.Adaptive.TailP0770B011
import Cloud.Adaptive.TailP0770B012
import Cloud.Adaptive.TailP0770B013
import Cloud.Adaptive.TailP0770B014
import Cloud.Adaptive.TailP0770B015

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0770
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0770B000.rows ++ (inputs TailP0770B001.rows ++ (inputs TailP0770B002.rows ++ (inputs TailP0770B003.rows ++ (inputs TailP0770B004.rows ++ (inputs TailP0770B005.rows ++ (inputs TailP0770B006.rows ++ (inputs TailP0770B007.rows ++ (inputs TailP0770B008.rows ++ (inputs TailP0770B009.rows ++ (inputs TailP0770B010.rows ++ (inputs TailP0770B011.rows ++ (inputs TailP0770B012.rows ++ (inputs TailP0770B013.rows ++ (inputs TailP0770B014.rows ++ (inputs TailP0770B015.rows ++ ([]))))))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 770) (commonBoxes (DirectRoute.table tailAdaptiveView 770) 770 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 770 :=
  signed_part checked (append_sound (TailP0770B000.sound) (append_sound (TailP0770B001.sound) (append_sound (TailP0770B002.sound) (append_sound (TailP0770B003.sound) (append_sound (TailP0770B004.sound) (append_sound (TailP0770B005.sound) (append_sound (TailP0770B006.sound) (append_sound (TailP0770B007.sound) (append_sound (TailP0770B008.sound) (append_sound (TailP0770B009.sound) (append_sound (TailP0770B010.sound) (append_sound (TailP0770B011.sound) (append_sound (TailP0770B012.sound) (append_sound (TailP0770B013.sound) (append_sound (TailP0770B014.sound) (append_sound (TailP0770B015.sound) (nil_sound tailAdaptiveView)))))))))))))))))
end FifthStrict.CloudAdaptive.TailP0770
