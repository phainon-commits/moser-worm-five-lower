import Cloud.Adaptive.FirstP0480
import Cloud.Adaptive.FirstP0481
import Cloud.Adaptive.FirstP0482
import Cloud.Adaptive.FirstP0483
import Cloud.Adaptive.FirstP0484
import Cloud.Adaptive.FirstP0485
import Cloud.Adaptive.FirstP0486
import Cloud.Adaptive.FirstP0487
import Cloud.Adaptive.FirstP0488
import Cloud.Adaptive.FirstP0489
import Cloud.Adaptive.FirstP0490
import Cloud.Adaptive.FirstP0491
import Cloud.Adaptive.FirstP0492
import Cloud.Adaptive.FirstP0493
import Cloud.Adaptive.FirstP0494
import Cloud.Adaptive.FirstP0495
import Cloud.Adaptive.FirstP0496
import Cloud.Adaptive.FirstP0497
import Cloud.Adaptive.FirstP0498
import Cloud.Adaptive.FirstP0499
import Cloud.Adaptive.FirstP0500
import Cloud.Adaptive.FirstP0501
import Cloud.Adaptive.FirstP0502
import Cloud.Adaptive.FirstP0503
import Cloud.Adaptive.FirstP0504
import Cloud.Adaptive.FirstP0505
import Cloud.Adaptive.FirstP0506
import Cloud.Adaptive.FirstP0507
import Cloud.Adaptive.FirstP0508
import Cloud.Adaptive.FirstP0509
import Cloud.Adaptive.FirstP0510
import Cloud.Adaptive.FirstP0511

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstG15
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511]
theorem sound : Good fifth0View firstAdaptiveView ids :=
  (good_cons (FirstP0480.sound) (good_cons (FirstP0481.sound) (good_cons (FirstP0482.sound) (good_cons (FirstP0483.sound) (good_cons (FirstP0484.sound) (good_cons (FirstP0485.sound) (good_cons (FirstP0486.sound) (good_cons (FirstP0487.sound) (good_cons (FirstP0488.sound) (good_cons (FirstP0489.sound) (good_cons (FirstP0490.sound) (good_cons (FirstP0491.sound) (good_cons (FirstP0492.sound) (good_cons (FirstP0493.sound) (good_cons (FirstP0494.sound) (good_cons (FirstP0495.sound) (good_cons (FirstP0496.sound) (good_cons (FirstP0497.sound) (good_cons (FirstP0498.sound) (good_cons (FirstP0499.sound) (good_cons (FirstP0500.sound) (good_cons (FirstP0501.sound) (good_cons (FirstP0502.sound) (good_cons (FirstP0503.sound) (good_cons (FirstP0504.sound) (good_cons (FirstP0505.sound) (good_cons (FirstP0506.sound) (good_cons (FirstP0507.sound) (good_cons (FirstP0508.sound) (good_cons (FirstP0509.sound) (good_cons (FirstP0510.sound) (good_cons (FirstP0511.sound) (good_nil fifth0View firstAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.FirstG15
