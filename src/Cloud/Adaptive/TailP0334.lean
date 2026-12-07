import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0334B000
import Cloud.Adaptive.TailP0334B001
import Cloud.Adaptive.TailP0334B002
import Cloud.Adaptive.TailP0334B003
import Cloud.Adaptive.TailP0334B004
import Cloud.Adaptive.TailP0334B005
import Cloud.Adaptive.TailP0334B006
import Cloud.Adaptive.TailP0334B007
import Cloud.Adaptive.TailP0334B008
import Cloud.Adaptive.TailP0334B009
import Cloud.Adaptive.TailP0334B010
import Cloud.Adaptive.TailP0334B011
import Cloud.Adaptive.TailP0334B012
import Cloud.Adaptive.TailP0334B013
import Cloud.Adaptive.TailP0334B014
import Cloud.Adaptive.TailP0334B015
import Cloud.Adaptive.TailP0334B016
import Cloud.Adaptive.TailP0334B017
import Cloud.Adaptive.TailP0334B018
import Cloud.Adaptive.TailP0334B019
import Cloud.Adaptive.TailP0334B020
import Cloud.Adaptive.TailP0334B021
import Cloud.Adaptive.TailP0334B022
import Cloud.Adaptive.TailP0334B023
import Cloud.Adaptive.TailP0334B024
import Cloud.Adaptive.TailP0334B025
import Cloud.Adaptive.TailP0334B026
import Cloud.Adaptive.TailP0334B027
import Cloud.Adaptive.TailP0334B028
import Cloud.Adaptive.TailP0334B029
import Cloud.Adaptive.TailP0334B030
import Cloud.Adaptive.TailP0334B031
import Cloud.Adaptive.TailP0334B032
import Cloud.Adaptive.TailP0334B033
import Cloud.Adaptive.TailP0334B034
import Cloud.Adaptive.TailP0334B035
import Cloud.Adaptive.TailP0334B036
import Cloud.Adaptive.TailP0334B037
import Cloud.Adaptive.TailP0334B038
import Cloud.Adaptive.TailP0334B039
import Cloud.Adaptive.TailP0334B040
import Cloud.Adaptive.TailP0334B041
import Cloud.Adaptive.TailP0334B042
import Cloud.Adaptive.TailP0334B043
import Cloud.Adaptive.TailP0334B044
import Cloud.Adaptive.TailP0334B045
import Cloud.Adaptive.TailP0334B046
import Cloud.Adaptive.TailP0334B047

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0334
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0334B000.rows ++ (inputs TailP0334B001.rows ++ (inputs TailP0334B002.rows ++ (inputs TailP0334B003.rows ++ (inputs TailP0334B004.rows ++ (inputs TailP0334B005.rows ++ (inputs TailP0334B006.rows ++ (inputs TailP0334B007.rows ++ (inputs TailP0334B008.rows ++ (inputs TailP0334B009.rows ++ (inputs TailP0334B010.rows ++ (inputs TailP0334B011.rows ++ (inputs TailP0334B012.rows ++ (inputs TailP0334B013.rows ++ (inputs TailP0334B014.rows ++ (inputs TailP0334B015.rows ++ (inputs TailP0334B016.rows ++ (inputs TailP0334B017.rows ++ (inputs TailP0334B018.rows ++ (inputs TailP0334B019.rows ++ (inputs TailP0334B020.rows ++ (inputs TailP0334B021.rows ++ (inputs TailP0334B022.rows ++ (inputs TailP0334B023.rows ++ (inputs TailP0334B024.rows ++ (inputs TailP0334B025.rows ++ (inputs TailP0334B026.rows ++ (inputs TailP0334B027.rows ++ (inputs TailP0334B028.rows ++ (inputs TailP0334B029.rows ++ (inputs TailP0334B030.rows ++ (inputs TailP0334B031.rows ++ (inputs TailP0334B032.rows ++ (inputs TailP0334B033.rows ++ (inputs TailP0334B034.rows ++ (inputs TailP0334B035.rows ++ (inputs TailP0334B036.rows ++ (inputs TailP0334B037.rows ++ (inputs TailP0334B038.rows ++ (inputs TailP0334B039.rows ++ (inputs TailP0334B040.rows ++ (inputs TailP0334B041.rows ++ (inputs TailP0334B042.rows ++ (inputs TailP0334B043.rows ++ (inputs TailP0334B044.rows ++ (inputs TailP0334B045.rows ++ (inputs TailP0334B046.rows ++ (inputs TailP0334B047.rows ++ ([]))))))))))))))))))))))))))))))))))))))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 334) (commonBoxes (DirectRoute.table tailAdaptiveView 334) 334 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 334 :=
  signed_part checked (append_sound (TailP0334B000.sound) (append_sound (TailP0334B001.sound) (append_sound (TailP0334B002.sound) (append_sound (TailP0334B003.sound) (append_sound (TailP0334B004.sound) (append_sound (TailP0334B005.sound) (append_sound (TailP0334B006.sound) (append_sound (TailP0334B007.sound) (append_sound (TailP0334B008.sound) (append_sound (TailP0334B009.sound) (append_sound (TailP0334B010.sound) (append_sound (TailP0334B011.sound) (append_sound (TailP0334B012.sound) (append_sound (TailP0334B013.sound) (append_sound (TailP0334B014.sound) (append_sound (TailP0334B015.sound) (append_sound (TailP0334B016.sound) (append_sound (TailP0334B017.sound) (append_sound (TailP0334B018.sound) (append_sound (TailP0334B019.sound) (append_sound (TailP0334B020.sound) (append_sound (TailP0334B021.sound) (append_sound (TailP0334B022.sound) (append_sound (TailP0334B023.sound) (append_sound (TailP0334B024.sound) (append_sound (TailP0334B025.sound) (append_sound (TailP0334B026.sound) (append_sound (TailP0334B027.sound) (append_sound (TailP0334B028.sound) (append_sound (TailP0334B029.sound) (append_sound (TailP0334B030.sound) (append_sound (TailP0334B031.sound) (append_sound (TailP0334B032.sound) (append_sound (TailP0334B033.sound) (append_sound (TailP0334B034.sound) (append_sound (TailP0334B035.sound) (append_sound (TailP0334B036.sound) (append_sound (TailP0334B037.sound) (append_sound (TailP0334B038.sound) (append_sound (TailP0334B039.sound) (append_sound (TailP0334B040.sound) (append_sound (TailP0334B041.sound) (append_sound (TailP0334B042.sound) (append_sound (TailP0334B043.sound) (append_sound (TailP0334B044.sound) (append_sound (TailP0334B045.sound) (append_sound (TailP0334B046.sound) (append_sound (TailP0334B047.sound) (nil_sound tailAdaptiveView)))))))))))))))))))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailP0334
