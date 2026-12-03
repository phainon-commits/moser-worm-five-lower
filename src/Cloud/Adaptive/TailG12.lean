import Cloud.Adaptive.TailP0384
import Cloud.Adaptive.TailP0385
import Cloud.Adaptive.TailP0386
import Cloud.Adaptive.TailP0387
import Cloud.Adaptive.TailP0388
import Cloud.Adaptive.TailP0389
import Cloud.Adaptive.TailP0390
import Cloud.Adaptive.TailP0391
import Cloud.Adaptive.TailP0392
import Cloud.Adaptive.TailP0393
import Cloud.Adaptive.TailP0394
import Cloud.Adaptive.TailP0395
import Cloud.Adaptive.TailP0396
import Cloud.Adaptive.TailP0397
import Cloud.Adaptive.TailP0398
import Cloud.Adaptive.TailP0399
import Cloud.Adaptive.TailP0400
import Cloud.Adaptive.TailP0401
import Cloud.Adaptive.TailP0402
import Cloud.Adaptive.TailP0403
import Cloud.Adaptive.TailP0404
import Cloud.Adaptive.TailP0405
import Cloud.Adaptive.TailP0406
import Cloud.Adaptive.TailP0407
import Cloud.Adaptive.TailP0408
import Cloud.Adaptive.TailP0409
import Cloud.Adaptive.TailP0410
import Cloud.Adaptive.TailP0411
import Cloud.Adaptive.TailP0412
import Cloud.Adaptive.TailP0413
import Cloud.Adaptive.TailP0414
import Cloud.Adaptive.TailP0415

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG12
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,410,411,412,413,414,415]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0384.sound) (good_cons (TailP0385.sound) (good_cons (TailP0386.sound) (good_cons (TailP0387.sound) (good_cons (TailP0388.sound) (good_cons (TailP0389.sound) (good_cons (TailP0390.sound) (good_cons (TailP0391.sound) (good_cons (TailP0392.sound) (good_cons (TailP0393.sound) (good_cons (TailP0394.sound) (good_cons (TailP0395.sound) (good_cons (TailP0396.sound) (good_cons (TailP0397.sound) (good_cons (TailP0398.sound) (good_cons (TailP0399.sound) (good_cons (TailP0400.sound) (good_cons (TailP0401.sound) (good_cons (TailP0402.sound) (good_cons (TailP0403.sound) (good_cons (TailP0404.sound) (good_cons (TailP0405.sound) (good_cons (TailP0406.sound) (good_cons (TailP0407.sound) (good_cons (TailP0408.sound) (good_cons (TailP0409.sound) (good_cons (TailP0410.sound) (good_cons (TailP0411.sound) (good_cons (TailP0412.sound) (good_cons (TailP0413.sound) (good_cons (TailP0414.sound) (good_cons (TailP0415.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG12
