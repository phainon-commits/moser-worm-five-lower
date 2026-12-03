import Cloud.Adaptive.TailP0480
import Cloud.Adaptive.TailP0481
import Cloud.Adaptive.TailP0482
import Cloud.Adaptive.TailP0483
import Cloud.Adaptive.TailP0484
import Cloud.Adaptive.TailP0485
import Cloud.Adaptive.TailP0486
import Cloud.Adaptive.TailP0487
import Cloud.Adaptive.TailP0488
import Cloud.Adaptive.TailP0489
import Cloud.Adaptive.TailP0490
import Cloud.Adaptive.TailP0491
import Cloud.Adaptive.TailP0492
import Cloud.Adaptive.TailP0493
import Cloud.Adaptive.TailP0494
import Cloud.Adaptive.TailP0495
import Cloud.Adaptive.TailP0496
import Cloud.Adaptive.TailP0497
import Cloud.Adaptive.TailP0498
import Cloud.Adaptive.TailP0499
import Cloud.Adaptive.TailP0500
import Cloud.Adaptive.TailP0501
import Cloud.Adaptive.TailP0502
import Cloud.Adaptive.TailP0503
import Cloud.Adaptive.TailP0504
import Cloud.Adaptive.TailP0505
import Cloud.Adaptive.TailP0506
import Cloud.Adaptive.TailP0507
import Cloud.Adaptive.TailP0508
import Cloud.Adaptive.TailP0509
import Cloud.Adaptive.TailP0510
import Cloud.Adaptive.TailP0511

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG15
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0480.sound) (good_cons (TailP0481.sound) (good_cons (TailP0482.sound) (good_cons (TailP0483.sound) (good_cons (TailP0484.sound) (good_cons (TailP0485.sound) (good_cons (TailP0486.sound) (good_cons (TailP0487.sound) (good_cons (TailP0488.sound) (good_cons (TailP0489.sound) (good_cons (TailP0490.sound) (good_cons (TailP0491.sound) (good_cons (TailP0492.sound) (good_cons (TailP0493.sound) (good_cons (TailP0494.sound) (good_cons (TailP0495.sound) (good_cons (TailP0496.sound) (good_cons (TailP0497.sound) (good_cons (TailP0498.sound) (good_cons (TailP0499.sound) (good_cons (TailP0500.sound) (good_cons (TailP0501.sound) (good_cons (TailP0502.sound) (good_cons (TailP0503.sound) (good_cons (TailP0504.sound) (good_cons (TailP0505.sound) (good_cons (TailP0506.sound) (good_cons (TailP0507.sound) (good_cons (TailP0508.sound) (good_cons (TailP0509.sound) (good_cons (TailP0510.sound) (good_cons (TailP0511.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG15
