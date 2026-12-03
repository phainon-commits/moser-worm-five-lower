import Cloud.Adaptive.TailP0096
import Cloud.Adaptive.TailP0097
import Cloud.Adaptive.TailP0098
import Cloud.Adaptive.TailP0099
import Cloud.Adaptive.TailP0100
import Cloud.Adaptive.TailP0101
import Cloud.Adaptive.TailP0102
import Cloud.Adaptive.TailP0103
import Cloud.Adaptive.TailP0104
import Cloud.Adaptive.TailP0105
import Cloud.Adaptive.TailP0106
import Cloud.Adaptive.TailP0107
import Cloud.Adaptive.TailP0108
import Cloud.Adaptive.TailP0109
import Cloud.Adaptive.TailP0110
import Cloud.Adaptive.TailP0111
import Cloud.Adaptive.TailP0112
import Cloud.Adaptive.TailP0113
import Cloud.Adaptive.TailP0114
import Cloud.Adaptive.TailP0115
import Cloud.Adaptive.TailP0116
import Cloud.Adaptive.TailP0117
import Cloud.Adaptive.TailP0118
import Cloud.Adaptive.TailP0119
import Cloud.Adaptive.TailP0120
import Cloud.Adaptive.TailP0121
import Cloud.Adaptive.TailP0122
import Cloud.Adaptive.TailP0123
import Cloud.Adaptive.TailP0124
import Cloud.Adaptive.TailP0125
import Cloud.Adaptive.TailP0126
import Cloud.Adaptive.TailP0127

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG03
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0096.sound) (good_cons (TailP0097.sound) (good_cons (TailP0098.sound) (good_cons (TailP0099.sound) (good_cons (TailP0100.sound) (good_cons (TailP0101.sound) (good_cons (TailP0102.sound) (good_cons (TailP0103.sound) (good_cons (TailP0104.sound) (good_cons (TailP0105.sound) (good_cons (TailP0106.sound) (good_cons (TailP0107.sound) (good_cons (TailP0108.sound) (good_cons (TailP0109.sound) (good_cons (TailP0110.sound) (good_cons (TailP0111.sound) (good_cons (TailP0112.sound) (good_cons (TailP0113.sound) (good_cons (TailP0114.sound) (good_cons (TailP0115.sound) (good_cons (TailP0116.sound) (good_cons (TailP0117.sound) (good_cons (TailP0118.sound) (good_cons (TailP0119.sound) (good_cons (TailP0120.sound) (good_cons (TailP0121.sound) (good_cons (TailP0122.sound) (good_cons (TailP0123.sound) (good_cons (TailP0124.sound) (good_cons (TailP0125.sound) (good_cons (TailP0126.sound) (good_cons (TailP0127.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG03
