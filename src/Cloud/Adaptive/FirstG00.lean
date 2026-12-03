import Cloud.Adaptive.FirstP0000
import Cloud.Adaptive.FirstP0001
import Cloud.Adaptive.FirstP0002
import Cloud.Adaptive.FirstP0003
import Cloud.Adaptive.FirstP0004
import Cloud.Adaptive.FirstP0005
import Cloud.Adaptive.FirstP0006
import Cloud.Adaptive.FirstP0007
import Cloud.Adaptive.FirstP0008
import Cloud.Adaptive.FirstP0009
import Cloud.Adaptive.FirstP0010
import Cloud.Adaptive.FirstP0011
import Cloud.Adaptive.FirstP0012
import Cloud.Adaptive.FirstP0013
import Cloud.Adaptive.FirstP0014
import Cloud.Adaptive.FirstP0015
import Cloud.Adaptive.FirstP0016
import Cloud.Adaptive.FirstP0017
import Cloud.Adaptive.FirstP0018
import Cloud.Adaptive.FirstP0019
import Cloud.Adaptive.FirstP0020
import Cloud.Adaptive.FirstP0021
import Cloud.Adaptive.FirstP0022
import Cloud.Adaptive.FirstP0023
import Cloud.Adaptive.FirstP0024
import Cloud.Adaptive.FirstP0025
import Cloud.Adaptive.FirstP0026
import Cloud.Adaptive.FirstP0027
import Cloud.Adaptive.FirstP0028
import Cloud.Adaptive.FirstP0029
import Cloud.Adaptive.FirstP0030
import Cloud.Adaptive.FirstP0031

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstG00
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
theorem sound : Good fifth0View firstAdaptiveView ids :=
  (good_cons (FirstP0000.sound) (good_cons (FirstP0001.sound) (good_cons (FirstP0002.sound) (good_cons (FirstP0003.sound) (good_cons (FirstP0004.sound) (good_cons (FirstP0005.sound) (good_cons (FirstP0006.sound) (good_cons (FirstP0007.sound) (good_cons (FirstP0008.sound) (good_cons (FirstP0009.sound) (good_cons (FirstP0010.sound) (good_cons (FirstP0011.sound) (good_cons (FirstP0012.sound) (good_cons (FirstP0013.sound) (good_cons (FirstP0014.sound) (good_cons (FirstP0015.sound) (good_cons (FirstP0016.sound) (good_cons (FirstP0017.sound) (good_cons (FirstP0018.sound) (good_cons (FirstP0019.sound) (good_cons (FirstP0020.sound) (good_cons (FirstP0021.sound) (good_cons (FirstP0022.sound) (good_cons (FirstP0023.sound) (good_cons (FirstP0024.sound) (good_cons (FirstP0025.sound) (good_cons (FirstP0026.sound) (good_cons (FirstP0027.sound) (good_cons (FirstP0028.sound) (good_cons (FirstP0029.sound) (good_cons (FirstP0030.sound) (good_cons (FirstP0031.sound) (good_nil fifth0View firstAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.FirstG00
