import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0609B000
import Cloud.Adaptive.TailP0609B001
import Cloud.Adaptive.TailP0609B002
import Cloud.Adaptive.TailP0609B003
import Cloud.Adaptive.TailP0609B004
import Cloud.Adaptive.TailP0609B005
import Cloud.Adaptive.TailP0609B006
import Cloud.Adaptive.TailP0609B007
import Cloud.Adaptive.TailP0609B008
import Cloud.Adaptive.TailP0609B009
import Cloud.Adaptive.TailP0609B010
import Cloud.Adaptive.TailP0609B011
import Cloud.Adaptive.TailP0609B012
import Cloud.Adaptive.TailP0609B013
import Cloud.Adaptive.TailP0609B014
import Cloud.Adaptive.TailP0609B015
import Cloud.Adaptive.TailP0609B016
import Cloud.Adaptive.TailP0609B017

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0609
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0609B000.rows ++ (inputs TailP0609B001.rows ++ (inputs TailP0609B002.rows ++ (inputs TailP0609B003.rows ++ (inputs TailP0609B004.rows ++ (inputs TailP0609B005.rows ++ (inputs TailP0609B006.rows ++ (inputs TailP0609B007.rows ++ (inputs TailP0609B008.rows ++ (inputs TailP0609B009.rows ++ (inputs TailP0609B010.rows ++ (inputs TailP0609B011.rows ++ (inputs TailP0609B012.rows ++ (inputs TailP0609B013.rows ++ (inputs TailP0609B014.rows ++ (inputs TailP0609B015.rows ++ (inputs TailP0609B016.rows ++ (inputs TailP0609B017.rows ++ ([]))))))))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 609) (commonBoxes (DirectRoute.table tailAdaptiveView 609) 609 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 609 :=
  signed_part checked (append_sound (TailP0609B000.sound) (append_sound (TailP0609B001.sound) (append_sound (TailP0609B002.sound) (append_sound (TailP0609B003.sound) (append_sound (TailP0609B004.sound) (append_sound (TailP0609B005.sound) (append_sound (TailP0609B006.sound) (append_sound (TailP0609B007.sound) (append_sound (TailP0609B008.sound) (append_sound (TailP0609B009.sound) (append_sound (TailP0609B010.sound) (append_sound (TailP0609B011.sound) (append_sound (TailP0609B012.sound) (append_sound (TailP0609B013.sound) (append_sound (TailP0609B014.sound) (append_sound (TailP0609B015.sound) (append_sound (TailP0609B016.sound) (append_sound (TailP0609B017.sound) (nil_sound tailAdaptiveView)))))))))))))))))))
end FifthStrict.CloudAdaptive.TailP0609
