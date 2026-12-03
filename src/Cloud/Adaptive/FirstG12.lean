import Cloud.Adaptive.FirstP0384
import Cloud.Adaptive.FirstP0385
import Cloud.Adaptive.FirstP0386
import Cloud.Adaptive.FirstP0387
import Cloud.Adaptive.FirstP0388
import Cloud.Adaptive.FirstP0389
import Cloud.Adaptive.FirstP0390
import Cloud.Adaptive.FirstP0391
import Cloud.Adaptive.FirstP0392
import Cloud.Adaptive.FirstP0393
import Cloud.Adaptive.FirstP0394
import Cloud.Adaptive.FirstP0395
import Cloud.Adaptive.FirstP0396
import Cloud.Adaptive.FirstP0397
import Cloud.Adaptive.FirstP0398
import Cloud.Adaptive.FirstP0399
import Cloud.Adaptive.FirstP0400
import Cloud.Adaptive.FirstP0401
import Cloud.Adaptive.FirstP0402
import Cloud.Adaptive.FirstP0403
import Cloud.Adaptive.FirstP0404
import Cloud.Adaptive.FirstP0405
import Cloud.Adaptive.FirstP0406
import Cloud.Adaptive.FirstP0407
import Cloud.Adaptive.FirstP0408
import Cloud.Adaptive.FirstP0409
import Cloud.Adaptive.FirstP0410
import Cloud.Adaptive.FirstP0411
import Cloud.Adaptive.FirstP0412
import Cloud.Adaptive.FirstP0413
import Cloud.Adaptive.FirstP0414
import Cloud.Adaptive.FirstP0415

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstG12
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,410,411,412,413,414,415]
theorem sound : Good fifth0View firstAdaptiveView ids :=
  (good_cons (FirstP0384.sound) (good_cons (FirstP0385.sound) (good_cons (FirstP0386.sound) (good_cons (FirstP0387.sound) (good_cons (FirstP0388.sound) (good_cons (FirstP0389.sound) (good_cons (FirstP0390.sound) (good_cons (FirstP0391.sound) (good_cons (FirstP0392.sound) (good_cons (FirstP0393.sound) (good_cons (FirstP0394.sound) (good_cons (FirstP0395.sound) (good_cons (FirstP0396.sound) (good_cons (FirstP0397.sound) (good_cons (FirstP0398.sound) (good_cons (FirstP0399.sound) (good_cons (FirstP0400.sound) (good_cons (FirstP0401.sound) (good_cons (FirstP0402.sound) (good_cons (FirstP0403.sound) (good_cons (FirstP0404.sound) (good_cons (FirstP0405.sound) (good_cons (FirstP0406.sound) (good_cons (FirstP0407.sound) (good_cons (FirstP0408.sound) (good_cons (FirstP0409.sound) (good_cons (FirstP0410.sound) (good_cons (FirstP0411.sound) (good_cons (FirstP0412.sound) (good_cons (FirstP0413.sound) (good_cons (FirstP0414.sound) (good_cons (FirstP0415.sound) (good_nil fifth0View firstAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.FirstG12
