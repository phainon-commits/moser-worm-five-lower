import Cloud.Adaptive.TailP0032
import Cloud.Adaptive.TailP0033
import Cloud.Adaptive.TailP0034
import Cloud.Adaptive.TailP0035
import Cloud.Adaptive.TailP0036
import Cloud.Adaptive.TailP0037
import Cloud.Adaptive.TailP0038
import Cloud.Adaptive.TailP0039
import Cloud.Adaptive.TailP0040
import Cloud.Adaptive.TailP0041
import Cloud.Adaptive.TailP0042
import Cloud.Adaptive.TailP0043
import Cloud.Adaptive.TailP0044
import Cloud.Adaptive.TailP0045
import Cloud.Adaptive.TailP0046
import Cloud.Adaptive.TailP0047
import Cloud.Adaptive.TailP0048
import Cloud.Adaptive.TailP0049
import Cloud.Adaptive.TailP0050
import Cloud.Adaptive.TailP0051
import Cloud.Adaptive.TailP0052
import Cloud.Adaptive.TailP0053
import Cloud.Adaptive.TailP0054
import Cloud.Adaptive.TailP0055
import Cloud.Adaptive.TailP0056
import Cloud.Adaptive.TailP0057
import Cloud.Adaptive.TailP0058
import Cloud.Adaptive.TailP0059
import Cloud.Adaptive.TailP0060
import Cloud.Adaptive.TailP0061
import Cloud.Adaptive.TailP0062
import Cloud.Adaptive.TailP0063

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG01
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0032.sound) (good_cons (TailP0033.sound) (good_cons (TailP0034.sound) (good_cons (TailP0035.sound) (good_cons (TailP0036.sound) (good_cons (TailP0037.sound) (good_cons (TailP0038.sound) (good_cons (TailP0039.sound) (good_cons (TailP0040.sound) (good_cons (TailP0041.sound) (good_cons (TailP0042.sound) (good_cons (TailP0043.sound) (good_cons (TailP0044.sound) (good_cons (TailP0045.sound) (good_cons (TailP0046.sound) (good_cons (TailP0047.sound) (good_cons (TailP0048.sound) (good_cons (TailP0049.sound) (good_cons (TailP0050.sound) (good_cons (TailP0051.sound) (good_cons (TailP0052.sound) (good_cons (TailP0053.sound) (good_cons (TailP0054.sound) (good_cons (TailP0055.sound) (good_cons (TailP0056.sound) (good_cons (TailP0057.sound) (good_cons (TailP0058.sound) (good_cons (TailP0059.sound) (good_cons (TailP0060.sound) (good_cons (TailP0061.sound) (good_cons (TailP0062.sound) (good_cons (TailP0063.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG01
