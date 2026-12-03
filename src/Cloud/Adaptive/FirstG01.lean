import Cloud.Adaptive.FirstP0032
import Cloud.Adaptive.FirstP0033
import Cloud.Adaptive.FirstP0034
import Cloud.Adaptive.FirstP0035
import Cloud.Adaptive.FirstP0036
import Cloud.Adaptive.FirstP0037
import Cloud.Adaptive.FirstP0038
import Cloud.Adaptive.FirstP0039
import Cloud.Adaptive.FirstP0040
import Cloud.Adaptive.FirstP0041
import Cloud.Adaptive.FirstP0042
import Cloud.Adaptive.FirstP0043
import Cloud.Adaptive.FirstP0044
import Cloud.Adaptive.FirstP0045
import Cloud.Adaptive.FirstP0046
import Cloud.Adaptive.FirstP0047
import Cloud.Adaptive.FirstP0048
import Cloud.Adaptive.FirstP0049
import Cloud.Adaptive.FirstP0050
import Cloud.Adaptive.FirstP0051
import Cloud.Adaptive.FirstP0052
import Cloud.Adaptive.FirstP0053
import Cloud.Adaptive.FirstP0054
import Cloud.Adaptive.FirstP0055
import Cloud.Adaptive.FirstP0056
import Cloud.Adaptive.FirstP0057
import Cloud.Adaptive.FirstP0058
import Cloud.Adaptive.FirstP0059
import Cloud.Adaptive.FirstP0060
import Cloud.Adaptive.FirstP0061
import Cloud.Adaptive.FirstP0062
import Cloud.Adaptive.FirstP0063

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstG01
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63]
theorem sound : Good fifth0View firstAdaptiveView ids :=
  (good_cons (FirstP0032.sound) (good_cons (FirstP0033.sound) (good_cons (FirstP0034.sound) (good_cons (FirstP0035.sound) (good_cons (FirstP0036.sound) (good_cons (FirstP0037.sound) (good_cons (FirstP0038.sound) (good_cons (FirstP0039.sound) (good_cons (FirstP0040.sound) (good_cons (FirstP0041.sound) (good_cons (FirstP0042.sound) (good_cons (FirstP0043.sound) (good_cons (FirstP0044.sound) (good_cons (FirstP0045.sound) (good_cons (FirstP0046.sound) (good_cons (FirstP0047.sound) (good_cons (FirstP0048.sound) (good_cons (FirstP0049.sound) (good_cons (FirstP0050.sound) (good_cons (FirstP0051.sound) (good_cons (FirstP0052.sound) (good_cons (FirstP0053.sound) (good_cons (FirstP0054.sound) (good_cons (FirstP0055.sound) (good_cons (FirstP0056.sound) (good_cons (FirstP0057.sound) (good_cons (FirstP0058.sound) (good_cons (FirstP0059.sound) (good_cons (FirstP0060.sound) (good_cons (FirstP0061.sound) (good_cons (FirstP0062.sound) (good_cons (FirstP0063.sound) (good_nil fifth0View firstAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.FirstG01
