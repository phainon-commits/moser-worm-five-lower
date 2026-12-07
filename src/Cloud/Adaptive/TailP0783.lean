import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0783B000
import Cloud.Adaptive.TailP0783B001
import Cloud.Adaptive.TailP0783B002
import Cloud.Adaptive.TailP0783B003
import Cloud.Adaptive.TailP0783B004
import Cloud.Adaptive.TailP0783B005
import Cloud.Adaptive.TailP0783B006
import Cloud.Adaptive.TailP0783B007
import Cloud.Adaptive.TailP0783B008
import Cloud.Adaptive.TailP0783B009
import Cloud.Adaptive.TailP0783B010
import Cloud.Adaptive.TailP0783B011
import Cloud.Adaptive.TailP0783B012
import Cloud.Adaptive.TailP0783B013
import Cloud.Adaptive.TailP0783B014
import Cloud.Adaptive.TailP0783B015
import Cloud.Adaptive.TailP0783B016
import Cloud.Adaptive.TailP0783B017
import Cloud.Adaptive.TailP0783B018
import Cloud.Adaptive.TailP0783B019
import Cloud.Adaptive.TailP0783B020
import Cloud.Adaptive.TailP0783B021
import Cloud.Adaptive.TailP0783B022
import Cloud.Adaptive.TailP0783B023
import Cloud.Adaptive.TailP0783B024
import Cloud.Adaptive.TailP0783B025
import Cloud.Adaptive.TailP0783B026
import Cloud.Adaptive.TailP0783B027
import Cloud.Adaptive.TailP0783B028
import Cloud.Adaptive.TailP0783B029
import Cloud.Adaptive.TailP0783B030
import Cloud.Adaptive.TailP0783B031
import Cloud.Adaptive.TailP0783B032
import Cloud.Adaptive.TailP0783B033
import Cloud.Adaptive.TailP0783B034
import Cloud.Adaptive.TailP0783B035
import Cloud.Adaptive.TailP0783B036
import Cloud.Adaptive.TailP0783B037
import Cloud.Adaptive.TailP0783B038
import Cloud.Adaptive.TailP0783B039
import Cloud.Adaptive.TailP0783B040
import Cloud.Adaptive.TailP0783B041
import Cloud.Adaptive.TailP0783B042
import Cloud.Adaptive.TailP0783B043
import Cloud.Adaptive.TailP0783B044
import Cloud.Adaptive.TailP0783B045
import Cloud.Adaptive.TailP0783B046
import Cloud.Adaptive.TailP0783B047
import Cloud.Adaptive.TailP0783B048
import Cloud.Adaptive.TailP0783B049
import Cloud.Adaptive.TailP0783B050
import Cloud.Adaptive.TailP0783B051

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0783
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0783B000.rows ++ (inputs TailP0783B001.rows ++ (inputs TailP0783B002.rows ++ (inputs TailP0783B003.rows ++ (inputs TailP0783B004.rows ++ (inputs TailP0783B005.rows ++ (inputs TailP0783B006.rows ++ (inputs TailP0783B007.rows ++ (inputs TailP0783B008.rows ++ (inputs TailP0783B009.rows ++ (inputs TailP0783B010.rows ++ (inputs TailP0783B011.rows ++ (inputs TailP0783B012.rows ++ (inputs TailP0783B013.rows ++ (inputs TailP0783B014.rows ++ (inputs TailP0783B015.rows ++ (inputs TailP0783B016.rows ++ (inputs TailP0783B017.rows ++ (inputs TailP0783B018.rows ++ (inputs TailP0783B019.rows ++ (inputs TailP0783B020.rows ++ (inputs TailP0783B021.rows ++ (inputs TailP0783B022.rows ++ (inputs TailP0783B023.rows ++ (inputs TailP0783B024.rows ++ (inputs TailP0783B025.rows ++ (inputs TailP0783B026.rows ++ (inputs TailP0783B027.rows ++ (inputs TailP0783B028.rows ++ (inputs TailP0783B029.rows ++ (inputs TailP0783B030.rows ++ (inputs TailP0783B031.rows ++ (inputs TailP0783B032.rows ++ (inputs TailP0783B033.rows ++ (inputs TailP0783B034.rows ++ (inputs TailP0783B035.rows ++ (inputs TailP0783B036.rows ++ (inputs TailP0783B037.rows ++ (inputs TailP0783B038.rows ++ (inputs TailP0783B039.rows ++ (inputs TailP0783B040.rows ++ (inputs TailP0783B041.rows ++ (inputs TailP0783B042.rows ++ (inputs TailP0783B043.rows ++ (inputs TailP0783B044.rows ++ (inputs TailP0783B045.rows ++ (inputs TailP0783B046.rows ++ (inputs TailP0783B047.rows ++ (inputs TailP0783B048.rows ++ (inputs TailP0783B049.rows ++ (inputs TailP0783B050.rows ++ (inputs TailP0783B051.rows ++ ([]))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 783) (commonBoxes (DirectRoute.table tailAdaptiveView 783) 783 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 783 :=
  signed_part checked (append_sound (TailP0783B000.sound) (append_sound (TailP0783B001.sound) (append_sound (TailP0783B002.sound) (append_sound (TailP0783B003.sound) (append_sound (TailP0783B004.sound) (append_sound (TailP0783B005.sound) (append_sound (TailP0783B006.sound) (append_sound (TailP0783B007.sound) (append_sound (TailP0783B008.sound) (append_sound (TailP0783B009.sound) (append_sound (TailP0783B010.sound) (append_sound (TailP0783B011.sound) (append_sound (TailP0783B012.sound) (append_sound (TailP0783B013.sound) (append_sound (TailP0783B014.sound) (append_sound (TailP0783B015.sound) (append_sound (TailP0783B016.sound) (append_sound (TailP0783B017.sound) (append_sound (TailP0783B018.sound) (append_sound (TailP0783B019.sound) (append_sound (TailP0783B020.sound) (append_sound (TailP0783B021.sound) (append_sound (TailP0783B022.sound) (append_sound (TailP0783B023.sound) (append_sound (TailP0783B024.sound) (append_sound (TailP0783B025.sound) (append_sound (TailP0783B026.sound) (append_sound (TailP0783B027.sound) (append_sound (TailP0783B028.sound) (append_sound (TailP0783B029.sound) (append_sound (TailP0783B030.sound) (append_sound (TailP0783B031.sound) (append_sound (TailP0783B032.sound) (append_sound (TailP0783B033.sound) (append_sound (TailP0783B034.sound) (append_sound (TailP0783B035.sound) (append_sound (TailP0783B036.sound) (append_sound (TailP0783B037.sound) (append_sound (TailP0783B038.sound) (append_sound (TailP0783B039.sound) (append_sound (TailP0783B040.sound) (append_sound (TailP0783B041.sound) (append_sound (TailP0783B042.sound) (append_sound (TailP0783B043.sound) (append_sound (TailP0783B044.sound) (append_sound (TailP0783B045.sound) (append_sound (TailP0783B046.sound) (append_sound (TailP0783B047.sound) (append_sound (TailP0783B048.sound) (append_sound (TailP0783B049.sound) (append_sound (TailP0783B050.sound) (append_sound (TailP0783B051.sound) (nil_sound tailAdaptiveView)))))))))))))))))))))))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailP0783
