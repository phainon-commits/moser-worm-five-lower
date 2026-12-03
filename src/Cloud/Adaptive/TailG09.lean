import Cloud.Adaptive.TailP0288
import Cloud.Adaptive.TailP0289
import Cloud.Adaptive.TailP0290
import Cloud.Adaptive.TailP0291
import Cloud.Adaptive.TailP0292
import Cloud.Adaptive.TailP0293
import Cloud.Adaptive.TailP0294
import Cloud.Adaptive.TailP0295
import Cloud.Adaptive.TailP0296
import Cloud.Adaptive.TailP0297
import Cloud.Adaptive.TailP0298
import Cloud.Adaptive.TailP0299
import Cloud.Adaptive.TailP0300
import Cloud.Adaptive.TailP0301
import Cloud.Adaptive.TailP0302
import Cloud.Adaptive.TailP0303
import Cloud.Adaptive.TailP0304
import Cloud.Adaptive.TailP0305
import Cloud.Adaptive.TailP0306
import Cloud.Adaptive.TailP0307
import Cloud.Adaptive.TailP0308
import Cloud.Adaptive.TailP0309
import Cloud.Adaptive.TailP0310
import Cloud.Adaptive.TailP0311
import Cloud.Adaptive.TailP0312
import Cloud.Adaptive.TailP0313
import Cloud.Adaptive.TailP0314
import Cloud.Adaptive.TailP0315
import Cloud.Adaptive.TailP0316
import Cloud.Adaptive.TailP0317
import Cloud.Adaptive.TailP0318
import Cloud.Adaptive.TailP0319

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG09
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0288.sound) (good_cons (TailP0289.sound) (good_cons (TailP0290.sound) (good_cons (TailP0291.sound) (good_cons (TailP0292.sound) (good_cons (TailP0293.sound) (good_cons (TailP0294.sound) (good_cons (TailP0295.sound) (good_cons (TailP0296.sound) (good_cons (TailP0297.sound) (good_cons (TailP0298.sound) (good_cons (TailP0299.sound) (good_cons (TailP0300.sound) (good_cons (TailP0301.sound) (good_cons (TailP0302.sound) (good_cons (TailP0303.sound) (good_cons (TailP0304.sound) (good_cons (TailP0305.sound) (good_cons (TailP0306.sound) (good_cons (TailP0307.sound) (good_cons (TailP0308.sound) (good_cons (TailP0309.sound) (good_cons (TailP0310.sound) (good_cons (TailP0311.sound) (good_cons (TailP0312.sound) (good_cons (TailP0313.sound) (good_cons (TailP0314.sound) (good_cons (TailP0315.sound) (good_cons (TailP0316.sound) (good_cons (TailP0317.sound) (good_cons (TailP0318.sound) (good_cons (TailP0319.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG09
