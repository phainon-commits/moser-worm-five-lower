import Cloud.Adaptive.TailP0448
import Cloud.Adaptive.TailP0449
import Cloud.Adaptive.TailP0450
import Cloud.Adaptive.TailP0451
import Cloud.Adaptive.TailP0452
import Cloud.Adaptive.TailP0453
import Cloud.Adaptive.TailP0454
import Cloud.Adaptive.TailP0455
import Cloud.Adaptive.TailP0456
import Cloud.Adaptive.TailP0457
import Cloud.Adaptive.TailP0458
import Cloud.Adaptive.TailP0459
import Cloud.Adaptive.TailP0460
import Cloud.Adaptive.TailP0461
import Cloud.Adaptive.TailP0462
import Cloud.Adaptive.TailP0463
import Cloud.Adaptive.TailP0464
import Cloud.Adaptive.TailP0465
import Cloud.Adaptive.TailP0466
import Cloud.Adaptive.TailP0467
import Cloud.Adaptive.TailP0468
import Cloud.Adaptive.TailP0469
import Cloud.Adaptive.TailP0470
import Cloud.Adaptive.TailP0471
import Cloud.Adaptive.TailP0472
import Cloud.Adaptive.TailP0473
import Cloud.Adaptive.TailP0474
import Cloud.Adaptive.TailP0475
import Cloud.Adaptive.TailP0476
import Cloud.Adaptive.TailP0477
import Cloud.Adaptive.TailP0478
import Cloud.Adaptive.TailP0479

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG14
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478,479]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0448.sound) (good_cons (TailP0449.sound) (good_cons (TailP0450.sound) (good_cons (TailP0451.sound) (good_cons (TailP0452.sound) (good_cons (TailP0453.sound) (good_cons (TailP0454.sound) (good_cons (TailP0455.sound) (good_cons (TailP0456.sound) (good_cons (TailP0457.sound) (good_cons (TailP0458.sound) (good_cons (TailP0459.sound) (good_cons (TailP0460.sound) (good_cons (TailP0461.sound) (good_cons (TailP0462.sound) (good_cons (TailP0463.sound) (good_cons (TailP0464.sound) (good_cons (TailP0465.sound) (good_cons (TailP0466.sound) (good_cons (TailP0467.sound) (good_cons (TailP0468.sound) (good_cons (TailP0469.sound) (good_cons (TailP0470.sound) (good_cons (TailP0471.sound) (good_cons (TailP0472.sound) (good_cons (TailP0473.sound) (good_cons (TailP0474.sound) (good_cons (TailP0475.sound) (good_cons (TailP0476.sound) (good_cons (TailP0477.sound) (good_cons (TailP0478.sound) (good_cons (TailP0479.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG14
