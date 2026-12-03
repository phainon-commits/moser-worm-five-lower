import Cloud.Adaptive.TailP0352
import Cloud.Adaptive.TailP0353
import Cloud.Adaptive.TailP0354
import Cloud.Adaptive.TailP0355
import Cloud.Adaptive.TailP0356
import Cloud.Adaptive.TailP0357
import Cloud.Adaptive.TailP0358
import Cloud.Adaptive.TailP0359
import Cloud.Adaptive.TailP0360
import Cloud.Adaptive.TailP0361
import Cloud.Adaptive.TailP0362
import Cloud.Adaptive.TailP0363
import Cloud.Adaptive.TailP0364
import Cloud.Adaptive.TailP0365
import Cloud.Adaptive.TailP0366
import Cloud.Adaptive.TailP0367
import Cloud.Adaptive.TailP0368
import Cloud.Adaptive.TailP0369
import Cloud.Adaptive.TailP0370
import Cloud.Adaptive.TailP0371
import Cloud.Adaptive.TailP0372
import Cloud.Adaptive.TailP0373
import Cloud.Adaptive.TailP0374
import Cloud.Adaptive.TailP0375
import Cloud.Adaptive.TailP0376
import Cloud.Adaptive.TailP0377
import Cloud.Adaptive.TailP0378
import Cloud.Adaptive.TailP0379
import Cloud.Adaptive.TailP0380
import Cloud.Adaptive.TailP0381
import Cloud.Adaptive.TailP0382
import Cloud.Adaptive.TailP0383

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG11
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0352.sound) (good_cons (TailP0353.sound) (good_cons (TailP0354.sound) (good_cons (TailP0355.sound) (good_cons (TailP0356.sound) (good_cons (TailP0357.sound) (good_cons (TailP0358.sound) (good_cons (TailP0359.sound) (good_cons (TailP0360.sound) (good_cons (TailP0361.sound) (good_cons (TailP0362.sound) (good_cons (TailP0363.sound) (good_cons (TailP0364.sound) (good_cons (TailP0365.sound) (good_cons (TailP0366.sound) (good_cons (TailP0367.sound) (good_cons (TailP0368.sound) (good_cons (TailP0369.sound) (good_cons (TailP0370.sound) (good_cons (TailP0371.sound) (good_cons (TailP0372.sound) (good_cons (TailP0373.sound) (good_cons (TailP0374.sound) (good_cons (TailP0375.sound) (good_cons (TailP0376.sound) (good_cons (TailP0377.sound) (good_cons (TailP0378.sound) (good_cons (TailP0379.sound) (good_cons (TailP0380.sound) (good_cons (TailP0381.sound) (good_cons (TailP0382.sound) (good_cons (TailP0383.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG11
