import Cloud.Adaptive.FirstP0064
import Cloud.Adaptive.FirstP0065
import Cloud.Adaptive.FirstP0066
import Cloud.Adaptive.FirstP0067
import Cloud.Adaptive.FirstP0068
import Cloud.Adaptive.FirstP0069
import Cloud.Adaptive.FirstP0070
import Cloud.Adaptive.FirstP0071
import Cloud.Adaptive.FirstP0072
import Cloud.Adaptive.FirstP0073
import Cloud.Adaptive.FirstP0074
import Cloud.Adaptive.FirstP0075
import Cloud.Adaptive.FirstP0076
import Cloud.Adaptive.FirstP0077
import Cloud.Adaptive.FirstP0078
import Cloud.Adaptive.FirstP0079
import Cloud.Adaptive.FirstP0080
import Cloud.Adaptive.FirstP0081
import Cloud.Adaptive.FirstP0082
import Cloud.Adaptive.FirstP0083
import Cloud.Adaptive.FirstP0084
import Cloud.Adaptive.FirstP0085
import Cloud.Adaptive.FirstP0086
import Cloud.Adaptive.FirstP0087
import Cloud.Adaptive.FirstP0088
import Cloud.Adaptive.FirstP0089
import Cloud.Adaptive.FirstP0090
import Cloud.Adaptive.FirstP0091
import Cloud.Adaptive.FirstP0092
import Cloud.Adaptive.FirstP0093
import Cloud.Adaptive.FirstP0094
import Cloud.Adaptive.FirstP0095

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstG02
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95]
theorem sound : Good fifth0View firstAdaptiveView ids :=
  (good_cons (FirstP0064.sound) (good_cons (FirstP0065.sound) (good_cons (FirstP0066.sound) (good_cons (FirstP0067.sound) (good_cons (FirstP0068.sound) (good_cons (FirstP0069.sound) (good_cons (FirstP0070.sound) (good_cons (FirstP0071.sound) (good_cons (FirstP0072.sound) (good_cons (FirstP0073.sound) (good_cons (FirstP0074.sound) (good_cons (FirstP0075.sound) (good_cons (FirstP0076.sound) (good_cons (FirstP0077.sound) (good_cons (FirstP0078.sound) (good_cons (FirstP0079.sound) (good_cons (FirstP0080.sound) (good_cons (FirstP0081.sound) (good_cons (FirstP0082.sound) (good_cons (FirstP0083.sound) (good_cons (FirstP0084.sound) (good_cons (FirstP0085.sound) (good_cons (FirstP0086.sound) (good_cons (FirstP0087.sound) (good_cons (FirstP0088.sound) (good_cons (FirstP0089.sound) (good_cons (FirstP0090.sound) (good_cons (FirstP0091.sound) (good_cons (FirstP0092.sound) (good_cons (FirstP0093.sound) (good_cons (FirstP0094.sound) (good_cons (FirstP0095.sound) (good_nil fifth0View firstAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.FirstG02
