import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0256B000
import Cloud.Adaptive.TailP0256B001
import Cloud.Adaptive.TailP0256B002
import Cloud.Adaptive.TailP0256B003
import Cloud.Adaptive.TailP0256B004
import Cloud.Adaptive.TailP0256B005
import Cloud.Adaptive.TailP0256B006
import Cloud.Adaptive.TailP0256B007
import Cloud.Adaptive.TailP0256B008
import Cloud.Adaptive.TailP0256B009
import Cloud.Adaptive.TailP0256B010
import Cloud.Adaptive.TailP0256B011
import Cloud.Adaptive.TailP0256B012
import Cloud.Adaptive.TailP0256B013
import Cloud.Adaptive.TailP0256B014
import Cloud.Adaptive.TailP0256B015
import Cloud.Adaptive.TailP0256B016
import Cloud.Adaptive.TailP0256B017
import Cloud.Adaptive.TailP0256B018
import Cloud.Adaptive.TailP0256B019
import Cloud.Adaptive.TailP0256B020
import Cloud.Adaptive.TailP0256B021
import Cloud.Adaptive.TailP0256B022
import Cloud.Adaptive.TailP0256B023
import Cloud.Adaptive.TailP0256B024
import Cloud.Adaptive.TailP0256B025
import Cloud.Adaptive.TailP0256B026
import Cloud.Adaptive.TailP0256B027
import Cloud.Adaptive.TailP0256B028
import Cloud.Adaptive.TailP0256B029
import Cloud.Adaptive.TailP0256B030
import Cloud.Adaptive.TailP0256B031
import Cloud.Adaptive.TailP0256B032
import Cloud.Adaptive.TailP0256B033
import Cloud.Adaptive.TailP0256B034
import Cloud.Adaptive.TailP0256B035
import Cloud.Adaptive.TailP0256B036
import Cloud.Adaptive.TailP0256B037
import Cloud.Adaptive.TailP0256B038
import Cloud.Adaptive.TailP0256B039
import Cloud.Adaptive.TailP0256B040
import Cloud.Adaptive.TailP0256B041
import Cloud.Adaptive.TailP0256B042

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0256
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0256B000.rows ++ (inputs TailP0256B001.rows ++ (inputs TailP0256B002.rows ++ (inputs TailP0256B003.rows ++ (inputs TailP0256B004.rows ++ (inputs TailP0256B005.rows ++ (inputs TailP0256B006.rows ++ (inputs TailP0256B007.rows ++ (inputs TailP0256B008.rows ++ (inputs TailP0256B009.rows ++ (inputs TailP0256B010.rows ++ (inputs TailP0256B011.rows ++ (inputs TailP0256B012.rows ++ (inputs TailP0256B013.rows ++ (inputs TailP0256B014.rows ++ (inputs TailP0256B015.rows ++ (inputs TailP0256B016.rows ++ (inputs TailP0256B017.rows ++ (inputs TailP0256B018.rows ++ (inputs TailP0256B019.rows ++ (inputs TailP0256B020.rows ++ (inputs TailP0256B021.rows ++ (inputs TailP0256B022.rows ++ (inputs TailP0256B023.rows ++ (inputs TailP0256B024.rows ++ (inputs TailP0256B025.rows ++ (inputs TailP0256B026.rows ++ (inputs TailP0256B027.rows ++ (inputs TailP0256B028.rows ++ (inputs TailP0256B029.rows ++ (inputs TailP0256B030.rows ++ (inputs TailP0256B031.rows ++ (inputs TailP0256B032.rows ++ (inputs TailP0256B033.rows ++ (inputs TailP0256B034.rows ++ (inputs TailP0256B035.rows ++ (inputs TailP0256B036.rows ++ (inputs TailP0256B037.rows ++ (inputs TailP0256B038.rows ++ (inputs TailP0256B039.rows ++ (inputs TailP0256B040.rows ++ (inputs TailP0256B041.rows ++ (inputs TailP0256B042.rows ++ ([])))))))))))))))))))))))))))))))))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 256) (commonBoxes (DirectRoute.table tailAdaptiveView 256) 256 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 256 :=
  signed_part checked (append_sound (TailP0256B000.sound) (append_sound (TailP0256B001.sound) (append_sound (TailP0256B002.sound) (append_sound (TailP0256B003.sound) (append_sound (TailP0256B004.sound) (append_sound (TailP0256B005.sound) (append_sound (TailP0256B006.sound) (append_sound (TailP0256B007.sound) (append_sound (TailP0256B008.sound) (append_sound (TailP0256B009.sound) (append_sound (TailP0256B010.sound) (append_sound (TailP0256B011.sound) (append_sound (TailP0256B012.sound) (append_sound (TailP0256B013.sound) (append_sound (TailP0256B014.sound) (append_sound (TailP0256B015.sound) (append_sound (TailP0256B016.sound) (append_sound (TailP0256B017.sound) (append_sound (TailP0256B018.sound) (append_sound (TailP0256B019.sound) (append_sound (TailP0256B020.sound) (append_sound (TailP0256B021.sound) (append_sound (TailP0256B022.sound) (append_sound (TailP0256B023.sound) (append_sound (TailP0256B024.sound) (append_sound (TailP0256B025.sound) (append_sound (TailP0256B026.sound) (append_sound (TailP0256B027.sound) (append_sound (TailP0256B028.sound) (append_sound (TailP0256B029.sound) (append_sound (TailP0256B030.sound) (append_sound (TailP0256B031.sound) (append_sound (TailP0256B032.sound) (append_sound (TailP0256B033.sound) (append_sound (TailP0256B034.sound) (append_sound (TailP0256B035.sound) (append_sound (TailP0256B036.sound) (append_sound (TailP0256B037.sound) (append_sound (TailP0256B038.sound) (append_sound (TailP0256B039.sound) (append_sound (TailP0256B040.sound) (append_sound (TailP0256B041.sound) (append_sound (TailP0256B042.sound) (nil_sound tailAdaptiveView))))))))))))))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailP0256
