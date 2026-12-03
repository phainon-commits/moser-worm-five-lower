import Cloud.Adaptive.TailP0800
import Cloud.Adaptive.TailP0801
import Cloud.Adaptive.TailP0802
import Cloud.Adaptive.TailP0803
import Cloud.Adaptive.TailP0804
import Cloud.Adaptive.TailP0805
import Cloud.Adaptive.TailP0806
import Cloud.Adaptive.TailP0807
import Cloud.Adaptive.TailP0808
import Cloud.Adaptive.TailP0809
import Cloud.Adaptive.TailP0810
import Cloud.Adaptive.TailP0811
import Cloud.Adaptive.TailP0812
import Cloud.Adaptive.TailP0813
import Cloud.Adaptive.TailP0814
import Cloud.Adaptive.TailP0815
import Cloud.Adaptive.TailP0816
import Cloud.Adaptive.TailP0817
import Cloud.Adaptive.TailP0818
import Cloud.Adaptive.TailP0819
import Cloud.Adaptive.TailP0820
import Cloud.Adaptive.TailP0821
import Cloud.Adaptive.TailP0822
import Cloud.Adaptive.TailP0823
import Cloud.Adaptive.TailP0824
import Cloud.Adaptive.TailP0825
import Cloud.Adaptive.TailP0826
import Cloud.Adaptive.TailP0827
import Cloud.Adaptive.TailP0828
import Cloud.Adaptive.TailP0829
import Cloud.Adaptive.TailP0830
import Cloud.Adaptive.TailP0831

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG25
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [800,801,802,803,804,805,806,807,808,809,810,811,812,813,814,815,816,817,818,819,820,821,822,823,824,825,826,827,828,829,830,831]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0800.sound) (good_cons (TailP0801.sound) (good_cons (TailP0802.sound) (good_cons (TailP0803.sound) (good_cons (TailP0804.sound) (good_cons (TailP0805.sound) (good_cons (TailP0806.sound) (good_cons (TailP0807.sound) (good_cons (TailP0808.sound) (good_cons (TailP0809.sound) (good_cons (TailP0810.sound) (good_cons (TailP0811.sound) (good_cons (TailP0812.sound) (good_cons (TailP0813.sound) (good_cons (TailP0814.sound) (good_cons (TailP0815.sound) (good_cons (TailP0816.sound) (good_cons (TailP0817.sound) (good_cons (TailP0818.sound) (good_cons (TailP0819.sound) (good_cons (TailP0820.sound) (good_cons (TailP0821.sound) (good_cons (TailP0822.sound) (good_cons (TailP0823.sound) (good_cons (TailP0824.sound) (good_cons (TailP0825.sound) (good_cons (TailP0826.sound) (good_cons (TailP0827.sound) (good_cons (TailP0828.sound) (good_cons (TailP0829.sound) (good_cons (TailP0830.sound) (good_cons (TailP0831.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG25
