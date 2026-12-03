import Cloud.Adaptive.TailP0064
import Cloud.Adaptive.TailP0065
import Cloud.Adaptive.TailP0066
import Cloud.Adaptive.TailP0067
import Cloud.Adaptive.TailP0068
import Cloud.Adaptive.TailP0069
import Cloud.Adaptive.TailP0070
import Cloud.Adaptive.TailP0071
import Cloud.Adaptive.TailP0072
import Cloud.Adaptive.TailP0073
import Cloud.Adaptive.TailP0074
import Cloud.Adaptive.TailP0075
import Cloud.Adaptive.TailP0076
import Cloud.Adaptive.TailP0077
import Cloud.Adaptive.TailP0078
import Cloud.Adaptive.TailP0079
import Cloud.Adaptive.TailP0080
import Cloud.Adaptive.TailP0081
import Cloud.Adaptive.TailP0082
import Cloud.Adaptive.TailP0083
import Cloud.Adaptive.TailP0084
import Cloud.Adaptive.TailP0085
import Cloud.Adaptive.TailP0086
import Cloud.Adaptive.TailP0087
import Cloud.Adaptive.TailP0088
import Cloud.Adaptive.TailP0089
import Cloud.Adaptive.TailP0090
import Cloud.Adaptive.TailP0091
import Cloud.Adaptive.TailP0092
import Cloud.Adaptive.TailP0093
import Cloud.Adaptive.TailP0094
import Cloud.Adaptive.TailP0095

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG02
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0064.sound) (good_cons (TailP0065.sound) (good_cons (TailP0066.sound) (good_cons (TailP0067.sound) (good_cons (TailP0068.sound) (good_cons (TailP0069.sound) (good_cons (TailP0070.sound) (good_cons (TailP0071.sound) (good_cons (TailP0072.sound) (good_cons (TailP0073.sound) (good_cons (TailP0074.sound) (good_cons (TailP0075.sound) (good_cons (TailP0076.sound) (good_cons (TailP0077.sound) (good_cons (TailP0078.sound) (good_cons (TailP0079.sound) (good_cons (TailP0080.sound) (good_cons (TailP0081.sound) (good_cons (TailP0082.sound) (good_cons (TailP0083.sound) (good_cons (TailP0084.sound) (good_cons (TailP0085.sound) (good_cons (TailP0086.sound) (good_cons (TailP0087.sound) (good_cons (TailP0088.sound) (good_cons (TailP0089.sound) (good_cons (TailP0090.sound) (good_cons (TailP0091.sound) (good_cons (TailP0092.sound) (good_cons (TailP0093.sound) (good_cons (TailP0094.sound) (good_cons (TailP0095.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG02
