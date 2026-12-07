import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0015B000
import Cloud.Adaptive.TailP0015B001
import Cloud.Adaptive.TailP0015B002
import Cloud.Adaptive.TailP0015B003
import Cloud.Adaptive.TailP0015B004
import Cloud.Adaptive.TailP0015B005
import Cloud.Adaptive.TailP0015B006
import Cloud.Adaptive.TailP0015B007
import Cloud.Adaptive.TailP0015B008
import Cloud.Adaptive.TailP0015B009
import Cloud.Adaptive.TailP0015B010
import Cloud.Adaptive.TailP0015B011
import Cloud.Adaptive.TailP0015B012

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0015
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0015B000.rows ++ (inputs TailP0015B001.rows ++ (inputs TailP0015B002.rows ++ (inputs TailP0015B003.rows ++ (inputs TailP0015B004.rows ++ (inputs TailP0015B005.rows ++ (inputs TailP0015B006.rows ++ (inputs TailP0015B007.rows ++ (inputs TailP0015B008.rows ++ (inputs TailP0015B009.rows ++ (inputs TailP0015B010.rows ++ (inputs TailP0015B011.rows ++ (inputs TailP0015B012.rows ++ ([])))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 15) (commonBoxes (DirectRoute.table tailAdaptiveView 15) 15 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 15 :=
  signed_part checked (append_sound (TailP0015B000.sound) (append_sound (TailP0015B001.sound) (append_sound (TailP0015B002.sound) (append_sound (TailP0015B003.sound) (append_sound (TailP0015B004.sound) (append_sound (TailP0015B005.sound) (append_sound (TailP0015B006.sound) (append_sound (TailP0015B007.sound) (append_sound (TailP0015B008.sound) (append_sound (TailP0015B009.sound) (append_sound (TailP0015B010.sound) (append_sound (TailP0015B011.sound) (append_sound (TailP0015B012.sound) (nil_sound tailAdaptiveView))))))))))))))
end FifthStrict.CloudAdaptive.TailP0015
