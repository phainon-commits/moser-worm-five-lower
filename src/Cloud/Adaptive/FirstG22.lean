import Cloud.Adaptive.FirstP0704
import Cloud.Adaptive.FirstP0705
import Cloud.Adaptive.FirstP0706
import Cloud.Adaptive.FirstP0707
import Cloud.Adaptive.FirstP0708
import Cloud.Adaptive.FirstP0709
import Cloud.Adaptive.FirstP0710
import Cloud.Adaptive.FirstP0711
import Cloud.Adaptive.FirstP0712
import Cloud.Adaptive.FirstP0713
import Cloud.Adaptive.FirstP0714
import Cloud.Adaptive.FirstP0715
import Cloud.Adaptive.FirstP0716
import Cloud.Adaptive.FirstP0717
import Cloud.Adaptive.FirstP0718
import Cloud.Adaptive.FirstP0719
import Cloud.Adaptive.FirstP0720
import Cloud.Adaptive.FirstP0721
import Cloud.Adaptive.FirstP0722
import Cloud.Adaptive.FirstP0723
import Cloud.Adaptive.FirstP0724
import Cloud.Adaptive.FirstP0725
import Cloud.Adaptive.FirstP0726
import Cloud.Adaptive.FirstP0727
import Cloud.Adaptive.FirstP0728
import Cloud.Adaptive.FirstP0729
import Cloud.Adaptive.FirstP0730
import Cloud.Adaptive.FirstP0731
import Cloud.Adaptive.FirstP0732
import Cloud.Adaptive.FirstP0733
import Cloud.Adaptive.FirstP0734
import Cloud.Adaptive.FirstP0735

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstG22
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735]
theorem sound : Good fifth0View firstAdaptiveView ids :=
  (good_cons (FirstP0704.sound) (good_cons (FirstP0705.sound) (good_cons (FirstP0706.sound) (good_cons (FirstP0707.sound) (good_cons (FirstP0708.sound) (good_cons (FirstP0709.sound) (good_cons (FirstP0710.sound) (good_cons (FirstP0711.sound) (good_cons (FirstP0712.sound) (good_cons (FirstP0713.sound) (good_cons (FirstP0714.sound) (good_cons (FirstP0715.sound) (good_cons (FirstP0716.sound) (good_cons (FirstP0717.sound) (good_cons (FirstP0718.sound) (good_cons (FirstP0719.sound) (good_cons (FirstP0720.sound) (good_cons (FirstP0721.sound) (good_cons (FirstP0722.sound) (good_cons (FirstP0723.sound) (good_cons (FirstP0724.sound) (good_cons (FirstP0725.sound) (good_cons (FirstP0726.sound) (good_cons (FirstP0727.sound) (good_cons (FirstP0728.sound) (good_cons (FirstP0729.sound) (good_cons (FirstP0730.sound) (good_cons (FirstP0731.sound) (good_cons (FirstP0732.sound) (good_cons (FirstP0733.sound) (good_cons (FirstP0734.sound) (good_cons (FirstP0735.sound) (good_nil fifth0View firstAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.FirstG22
