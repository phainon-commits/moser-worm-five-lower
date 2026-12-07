import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0577B000
import Cloud.Adaptive.TailP0577B001
import Cloud.Adaptive.TailP0577B002
import Cloud.Adaptive.TailP0577B003
import Cloud.Adaptive.TailP0577B004
import Cloud.Adaptive.TailP0577B005
import Cloud.Adaptive.TailP0577B006
import Cloud.Adaptive.TailP0577B007
import Cloud.Adaptive.TailP0577B008
import Cloud.Adaptive.TailP0577B009
import Cloud.Adaptive.TailP0577B010
import Cloud.Adaptive.TailP0577B011
import Cloud.Adaptive.TailP0577B012
import Cloud.Adaptive.TailP0577B013
import Cloud.Adaptive.TailP0577B014
import Cloud.Adaptive.TailP0577B015
import Cloud.Adaptive.TailP0577B016
import Cloud.Adaptive.TailP0577B017
import Cloud.Adaptive.TailP0577B018
import Cloud.Adaptive.TailP0577B019
import Cloud.Adaptive.TailP0577B020
import Cloud.Adaptive.TailP0577B021
import Cloud.Adaptive.TailP0577B022
import Cloud.Adaptive.TailP0577B023
import Cloud.Adaptive.TailP0577B024
import Cloud.Adaptive.TailP0577B025
import Cloud.Adaptive.TailP0577B026
import Cloud.Adaptive.TailP0577B027
import Cloud.Adaptive.TailP0577B028
import Cloud.Adaptive.TailP0577B029
import Cloud.Adaptive.TailP0577B030
import Cloud.Adaptive.TailP0577B031
import Cloud.Adaptive.TailP0577B032
import Cloud.Adaptive.TailP0577B033
import Cloud.Adaptive.TailP0577B034
import Cloud.Adaptive.TailP0577B035

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0577
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0577B000.rows ++ (inputs TailP0577B001.rows ++ (inputs TailP0577B002.rows ++ (inputs TailP0577B003.rows ++ (inputs TailP0577B004.rows ++ (inputs TailP0577B005.rows ++ (inputs TailP0577B006.rows ++ (inputs TailP0577B007.rows ++ (inputs TailP0577B008.rows ++ (inputs TailP0577B009.rows ++ (inputs TailP0577B010.rows ++ (inputs TailP0577B011.rows ++ (inputs TailP0577B012.rows ++ (inputs TailP0577B013.rows ++ (inputs TailP0577B014.rows ++ (inputs TailP0577B015.rows ++ (inputs TailP0577B016.rows ++ (inputs TailP0577B017.rows ++ (inputs TailP0577B018.rows ++ (inputs TailP0577B019.rows ++ (inputs TailP0577B020.rows ++ (inputs TailP0577B021.rows ++ (inputs TailP0577B022.rows ++ (inputs TailP0577B023.rows ++ (inputs TailP0577B024.rows ++ (inputs TailP0577B025.rows ++ (inputs TailP0577B026.rows ++ (inputs TailP0577B027.rows ++ (inputs TailP0577B028.rows ++ (inputs TailP0577B029.rows ++ (inputs TailP0577B030.rows ++ (inputs TailP0577B031.rows ++ (inputs TailP0577B032.rows ++ (inputs TailP0577B033.rows ++ (inputs TailP0577B034.rows ++ (inputs TailP0577B035.rows ++ ([]))))))))))))))))))))))))))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 577) (commonBoxes (DirectRoute.table tailAdaptiveView 577) 577 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 577 :=
  signed_part checked (append_sound (TailP0577B000.sound) (append_sound (TailP0577B001.sound) (append_sound (TailP0577B002.sound) (append_sound (TailP0577B003.sound) (append_sound (TailP0577B004.sound) (append_sound (TailP0577B005.sound) (append_sound (TailP0577B006.sound) (append_sound (TailP0577B007.sound) (append_sound (TailP0577B008.sound) (append_sound (TailP0577B009.sound) (append_sound (TailP0577B010.sound) (append_sound (TailP0577B011.sound) (append_sound (TailP0577B012.sound) (append_sound (TailP0577B013.sound) (append_sound (TailP0577B014.sound) (append_sound (TailP0577B015.sound) (append_sound (TailP0577B016.sound) (append_sound (TailP0577B017.sound) (append_sound (TailP0577B018.sound) (append_sound (TailP0577B019.sound) (append_sound (TailP0577B020.sound) (append_sound (TailP0577B021.sound) (append_sound (TailP0577B022.sound) (append_sound (TailP0577B023.sound) (append_sound (TailP0577B024.sound) (append_sound (TailP0577B025.sound) (append_sound (TailP0577B026.sound) (append_sound (TailP0577B027.sound) (append_sound (TailP0577B028.sound) (append_sound (TailP0577B029.sound) (append_sound (TailP0577B030.sound) (append_sound (TailP0577B031.sound) (append_sound (TailP0577B032.sound) (append_sound (TailP0577B033.sound) (append_sound (TailP0577B034.sound) (append_sound (TailP0577B035.sound) (nil_sound tailAdaptiveView)))))))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailP0577
