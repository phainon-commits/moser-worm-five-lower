import Cloud.Adaptive.TailP0608
import Cloud.Adaptive.TailP0609
import Cloud.Adaptive.TailP0610
import Cloud.Adaptive.TailP0611
import Cloud.Adaptive.TailP0612
import Cloud.Adaptive.TailP0613
import Cloud.Adaptive.TailP0614
import Cloud.Adaptive.TailP0615
import Cloud.Adaptive.TailP0616
import Cloud.Adaptive.TailP0617
import Cloud.Adaptive.TailP0618
import Cloud.Adaptive.TailP0619
import Cloud.Adaptive.TailP0620
import Cloud.Adaptive.TailP0621
import Cloud.Adaptive.TailP0622
import Cloud.Adaptive.TailP0623
import Cloud.Adaptive.TailP0624
import Cloud.Adaptive.TailP0625
import Cloud.Adaptive.TailP0626
import Cloud.Adaptive.TailP0627
import Cloud.Adaptive.TailP0628
import Cloud.Adaptive.TailP0629
import Cloud.Adaptive.TailP0630
import Cloud.Adaptive.TailP0631
import Cloud.Adaptive.TailP0632
import Cloud.Adaptive.TailP0633
import Cloud.Adaptive.TailP0634
import Cloud.Adaptive.TailP0635
import Cloud.Adaptive.TailP0636
import Cloud.Adaptive.TailP0637
import Cloud.Adaptive.TailP0638
import Cloud.Adaptive.TailP0639

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG19
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,639]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0608.sound) (good_cons (TailP0609.sound) (good_cons (TailP0610.sound) (good_cons (TailP0611.sound) (good_cons (TailP0612.sound) (good_cons (TailP0613.sound) (good_cons (TailP0614.sound) (good_cons (TailP0615.sound) (good_cons (TailP0616.sound) (good_cons (TailP0617.sound) (good_cons (TailP0618.sound) (good_cons (TailP0619.sound) (good_cons (TailP0620.sound) (good_cons (TailP0621.sound) (good_cons (TailP0622.sound) (good_cons (TailP0623.sound) (good_cons (TailP0624.sound) (good_cons (TailP0625.sound) (good_cons (TailP0626.sound) (good_cons (TailP0627.sound) (good_cons (TailP0628.sound) (good_cons (TailP0629.sound) (good_cons (TailP0630.sound) (good_cons (TailP0631.sound) (good_cons (TailP0632.sound) (good_cons (TailP0633.sound) (good_cons (TailP0634.sound) (good_cons (TailP0635.sound) (good_cons (TailP0636.sound) (good_cons (TailP0637.sound) (good_cons (TailP0638.sound) (good_cons (TailP0639.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG19
