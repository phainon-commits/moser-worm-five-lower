import Cloud.Adaptive.TailP0672
import Cloud.Adaptive.TailP0673
import Cloud.Adaptive.TailP0674
import Cloud.Adaptive.TailP0675
import Cloud.Adaptive.TailP0676
import Cloud.Adaptive.TailP0677
import Cloud.Adaptive.TailP0678
import Cloud.Adaptive.TailP0679
import Cloud.Adaptive.TailP0680
import Cloud.Adaptive.TailP0681
import Cloud.Adaptive.TailP0682
import Cloud.Adaptive.TailP0683
import Cloud.Adaptive.TailP0684
import Cloud.Adaptive.TailP0685
import Cloud.Adaptive.TailP0686
import Cloud.Adaptive.TailP0687
import Cloud.Adaptive.TailP0688
import Cloud.Adaptive.TailP0689
import Cloud.Adaptive.TailP0690
import Cloud.Adaptive.TailP0691
import Cloud.Adaptive.TailP0692
import Cloud.Adaptive.TailP0693
import Cloud.Adaptive.TailP0694
import Cloud.Adaptive.TailP0695
import Cloud.Adaptive.TailP0696
import Cloud.Adaptive.TailP0697
import Cloud.Adaptive.TailP0698
import Cloud.Adaptive.TailP0699
import Cloud.Adaptive.TailP0700
import Cloud.Adaptive.TailP0701
import Cloud.Adaptive.TailP0702
import Cloud.Adaptive.TailP0703

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG21
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0672.sound) (good_cons (TailP0673.sound) (good_cons (TailP0674.sound) (good_cons (TailP0675.sound) (good_cons (TailP0676.sound) (good_cons (TailP0677.sound) (good_cons (TailP0678.sound) (good_cons (TailP0679.sound) (good_cons (TailP0680.sound) (good_cons (TailP0681.sound) (good_cons (TailP0682.sound) (good_cons (TailP0683.sound) (good_cons (TailP0684.sound) (good_cons (TailP0685.sound) (good_cons (TailP0686.sound) (good_cons (TailP0687.sound) (good_cons (TailP0688.sound) (good_cons (TailP0689.sound) (good_cons (TailP0690.sound) (good_cons (TailP0691.sound) (good_cons (TailP0692.sound) (good_cons (TailP0693.sound) (good_cons (TailP0694.sound) (good_cons (TailP0695.sound) (good_cons (TailP0696.sound) (good_cons (TailP0697.sound) (good_cons (TailP0698.sound) (good_cons (TailP0699.sound) (good_cons (TailP0700.sound) (good_cons (TailP0701.sound) (good_cons (TailP0702.sound) (good_cons (TailP0703.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG21
