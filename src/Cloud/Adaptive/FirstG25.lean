import Cloud.Adaptive.FirstP0800
import Cloud.Adaptive.FirstP0801
import Cloud.Adaptive.FirstP0802
import Cloud.Adaptive.FirstP0803
import Cloud.Adaptive.FirstP0804
import Cloud.Adaptive.FirstP0805
import Cloud.Adaptive.FirstP0806
import Cloud.Adaptive.FirstP0807
import Cloud.Adaptive.FirstP0808
import Cloud.Adaptive.FirstP0809
import Cloud.Adaptive.FirstP0810
import Cloud.Adaptive.FirstP0811
import Cloud.Adaptive.FirstP0812
import Cloud.Adaptive.FirstP0813
import Cloud.Adaptive.FirstP0814
import Cloud.Adaptive.FirstP0815
import Cloud.Adaptive.FirstP0816
import Cloud.Adaptive.FirstP0817
import Cloud.Adaptive.FirstP0818
import Cloud.Adaptive.FirstP0819
import Cloud.Adaptive.FirstP0820
import Cloud.Adaptive.FirstP0821
import Cloud.Adaptive.FirstP0822
import Cloud.Adaptive.FirstP0823
import Cloud.Adaptive.FirstP0824
import Cloud.Adaptive.FirstP0825
import Cloud.Adaptive.FirstP0826
import Cloud.Adaptive.FirstP0827
import Cloud.Adaptive.FirstP0828
import Cloud.Adaptive.FirstP0829
import Cloud.Adaptive.FirstP0830
import Cloud.Adaptive.FirstP0831

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstG25
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [800,801,802,803,804,805,806,807,808,809,810,811,812,813,814,815,816,817,818,819,820,821,822,823,824,825,826,827,828,829,830,831]
theorem sound : Good fifth0View firstAdaptiveView ids :=
  (good_cons (FirstP0800.sound) (good_cons (FirstP0801.sound) (good_cons (FirstP0802.sound) (good_cons (FirstP0803.sound) (good_cons (FirstP0804.sound) (good_cons (FirstP0805.sound) (good_cons (FirstP0806.sound) (good_cons (FirstP0807.sound) (good_cons (FirstP0808.sound) (good_cons (FirstP0809.sound) (good_cons (FirstP0810.sound) (good_cons (FirstP0811.sound) (good_cons (FirstP0812.sound) (good_cons (FirstP0813.sound) (good_cons (FirstP0814.sound) (good_cons (FirstP0815.sound) (good_cons (FirstP0816.sound) (good_cons (FirstP0817.sound) (good_cons (FirstP0818.sound) (good_cons (FirstP0819.sound) (good_cons (FirstP0820.sound) (good_cons (FirstP0821.sound) (good_cons (FirstP0822.sound) (good_cons (FirstP0823.sound) (good_cons (FirstP0824.sound) (good_cons (FirstP0825.sound) (good_cons (FirstP0826.sound) (good_cons (FirstP0827.sound) (good_cons (FirstP0828.sound) (good_cons (FirstP0829.sound) (good_cons (FirstP0830.sound) (good_cons (FirstP0831.sound) (good_nil fifth0View firstAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.FirstG25
