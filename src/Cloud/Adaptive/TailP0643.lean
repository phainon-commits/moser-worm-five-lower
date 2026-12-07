import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0643B000
import Cloud.Adaptive.TailP0643B001
import Cloud.Adaptive.TailP0643B002
import Cloud.Adaptive.TailP0643B003
import Cloud.Adaptive.TailP0643B004
import Cloud.Adaptive.TailP0643B005
import Cloud.Adaptive.TailP0643B006
import Cloud.Adaptive.TailP0643B007
import Cloud.Adaptive.TailP0643B008
import Cloud.Adaptive.TailP0643B009
import Cloud.Adaptive.TailP0643B010
import Cloud.Adaptive.TailP0643B011
import Cloud.Adaptive.TailP0643B012
import Cloud.Adaptive.TailP0643B013
import Cloud.Adaptive.TailP0643B014
import Cloud.Adaptive.TailP0643B015
import Cloud.Adaptive.TailP0643B016
import Cloud.Adaptive.TailP0643B017
import Cloud.Adaptive.TailP0643B018
import Cloud.Adaptive.TailP0643B019
import Cloud.Adaptive.TailP0643B020

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0643
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0643B000.rows ++ (inputs TailP0643B001.rows ++ (inputs TailP0643B002.rows ++ (inputs TailP0643B003.rows ++ (inputs TailP0643B004.rows ++ (inputs TailP0643B005.rows ++ (inputs TailP0643B006.rows ++ (inputs TailP0643B007.rows ++ (inputs TailP0643B008.rows ++ (inputs TailP0643B009.rows ++ (inputs TailP0643B010.rows ++ (inputs TailP0643B011.rows ++ (inputs TailP0643B012.rows ++ (inputs TailP0643B013.rows ++ (inputs TailP0643B014.rows ++ (inputs TailP0643B015.rows ++ (inputs TailP0643B016.rows ++ (inputs TailP0643B017.rows ++ (inputs TailP0643B018.rows ++ (inputs TailP0643B019.rows ++ (inputs TailP0643B020.rows ++ ([])))))))))))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 643) (commonBoxes (DirectRoute.table tailAdaptiveView 643) 643 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 643 :=
  signed_part checked (append_sound (TailP0643B000.sound) (append_sound (TailP0643B001.sound) (append_sound (TailP0643B002.sound) (append_sound (TailP0643B003.sound) (append_sound (TailP0643B004.sound) (append_sound (TailP0643B005.sound) (append_sound (TailP0643B006.sound) (append_sound (TailP0643B007.sound) (append_sound (TailP0643B008.sound) (append_sound (TailP0643B009.sound) (append_sound (TailP0643B010.sound) (append_sound (TailP0643B011.sound) (append_sound (TailP0643B012.sound) (append_sound (TailP0643B013.sound) (append_sound (TailP0643B014.sound) (append_sound (TailP0643B015.sound) (append_sound (TailP0643B016.sound) (append_sound (TailP0643B017.sound) (append_sound (TailP0643B018.sound) (append_sound (TailP0643B019.sound) (append_sound (TailP0643B020.sound) (nil_sound tailAdaptiveView))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailP0643
