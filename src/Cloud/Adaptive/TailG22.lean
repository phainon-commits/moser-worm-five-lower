import Cloud.Adaptive.TailP0704
import Cloud.Adaptive.TailP0705
import Cloud.Adaptive.TailP0706
import Cloud.Adaptive.TailP0707
import Cloud.Adaptive.TailP0708
import Cloud.Adaptive.TailP0709
import Cloud.Adaptive.TailP0710
import Cloud.Adaptive.TailP0711
import Cloud.Adaptive.TailP0712
import Cloud.Adaptive.TailP0713
import Cloud.Adaptive.TailP0714
import Cloud.Adaptive.TailP0715
import Cloud.Adaptive.TailP0716
import Cloud.Adaptive.TailP0717
import Cloud.Adaptive.TailP0718
import Cloud.Adaptive.TailP0719
import Cloud.Adaptive.TailP0720
import Cloud.Adaptive.TailP0721
import Cloud.Adaptive.TailP0722
import Cloud.Adaptive.TailP0723
import Cloud.Adaptive.TailP0724
import Cloud.Adaptive.TailP0725
import Cloud.Adaptive.TailP0726
import Cloud.Adaptive.TailP0727
import Cloud.Adaptive.TailP0728
import Cloud.Adaptive.TailP0729
import Cloud.Adaptive.TailP0730
import Cloud.Adaptive.TailP0731
import Cloud.Adaptive.TailP0732
import Cloud.Adaptive.TailP0733
import Cloud.Adaptive.TailP0734
import Cloud.Adaptive.TailP0735

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG22
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0704.sound) (good_cons (TailP0705.sound) (good_cons (TailP0706.sound) (good_cons (TailP0707.sound) (good_cons (TailP0708.sound) (good_cons (TailP0709.sound) (good_cons (TailP0710.sound) (good_cons (TailP0711.sound) (good_cons (TailP0712.sound) (good_cons (TailP0713.sound) (good_cons (TailP0714.sound) (good_cons (TailP0715.sound) (good_cons (TailP0716.sound) (good_cons (TailP0717.sound) (good_cons (TailP0718.sound) (good_cons (TailP0719.sound) (good_cons (TailP0720.sound) (good_cons (TailP0721.sound) (good_cons (TailP0722.sound) (good_cons (TailP0723.sound) (good_cons (TailP0724.sound) (good_cons (TailP0725.sound) (good_cons (TailP0726.sound) (good_cons (TailP0727.sound) (good_cons (TailP0728.sound) (good_cons (TailP0729.sound) (good_cons (TailP0730.sound) (good_cons (TailP0731.sound) (good_cons (TailP0732.sound) (good_cons (TailP0733.sound) (good_cons (TailP0734.sound) (good_cons (TailP0735.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG22
