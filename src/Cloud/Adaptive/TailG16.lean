import Cloud.Adaptive.TailP0512
import Cloud.Adaptive.TailP0513
import Cloud.Adaptive.TailP0514
import Cloud.Adaptive.TailP0515
import Cloud.Adaptive.TailP0516
import Cloud.Adaptive.TailP0517
import Cloud.Adaptive.TailP0518
import Cloud.Adaptive.TailP0519
import Cloud.Adaptive.TailP0520
import Cloud.Adaptive.TailP0521
import Cloud.Adaptive.TailP0522
import Cloud.Adaptive.TailP0523
import Cloud.Adaptive.TailP0524
import Cloud.Adaptive.TailP0525
import Cloud.Adaptive.TailP0526
import Cloud.Adaptive.TailP0527
import Cloud.Adaptive.TailP0528
import Cloud.Adaptive.TailP0529
import Cloud.Adaptive.TailP0530
import Cloud.Adaptive.TailP0531
import Cloud.Adaptive.TailP0532
import Cloud.Adaptive.TailP0533
import Cloud.Adaptive.TailP0534
import Cloud.Adaptive.TailP0535
import Cloud.Adaptive.TailP0536
import Cloud.Adaptive.TailP0537
import Cloud.Adaptive.TailP0538
import Cloud.Adaptive.TailP0539
import Cloud.Adaptive.TailP0540
import Cloud.Adaptive.TailP0541
import Cloud.Adaptive.TailP0542
import Cloud.Adaptive.TailP0543

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG16
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0512.sound) (good_cons (TailP0513.sound) (good_cons (TailP0514.sound) (good_cons (TailP0515.sound) (good_cons (TailP0516.sound) (good_cons (TailP0517.sound) (good_cons (TailP0518.sound) (good_cons (TailP0519.sound) (good_cons (TailP0520.sound) (good_cons (TailP0521.sound) (good_cons (TailP0522.sound) (good_cons (TailP0523.sound) (good_cons (TailP0524.sound) (good_cons (TailP0525.sound) (good_cons (TailP0526.sound) (good_cons (TailP0527.sound) (good_cons (TailP0528.sound) (good_cons (TailP0529.sound) (good_cons (TailP0530.sound) (good_cons (TailP0531.sound) (good_cons (TailP0532.sound) (good_cons (TailP0533.sound) (good_cons (TailP0534.sound) (good_cons (TailP0535.sound) (good_cons (TailP0536.sound) (good_cons (TailP0537.sound) (good_cons (TailP0538.sound) (good_cons (TailP0539.sound) (good_cons (TailP0540.sound) (good_cons (TailP0541.sound) (good_cons (TailP0542.sound) (good_cons (TailP0543.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG16
