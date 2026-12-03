import Cloud.Adaptive.FirstP0672
import Cloud.Adaptive.FirstP0673
import Cloud.Adaptive.FirstP0674
import Cloud.Adaptive.FirstP0675
import Cloud.Adaptive.FirstP0676
import Cloud.Adaptive.FirstP0677
import Cloud.Adaptive.FirstP0678
import Cloud.Adaptive.FirstP0679
import Cloud.Adaptive.FirstP0680
import Cloud.Adaptive.FirstP0681
import Cloud.Adaptive.FirstP0682
import Cloud.Adaptive.FirstP0683
import Cloud.Adaptive.FirstP0684
import Cloud.Adaptive.FirstP0685
import Cloud.Adaptive.FirstP0686
import Cloud.Adaptive.FirstP0687
import Cloud.Adaptive.FirstP0688
import Cloud.Adaptive.FirstP0689
import Cloud.Adaptive.FirstP0690
import Cloud.Adaptive.FirstP0691
import Cloud.Adaptive.FirstP0692
import Cloud.Adaptive.FirstP0693
import Cloud.Adaptive.FirstP0694
import Cloud.Adaptive.FirstP0695
import Cloud.Adaptive.FirstP0696
import Cloud.Adaptive.FirstP0697
import Cloud.Adaptive.FirstP0698
import Cloud.Adaptive.FirstP0699
import Cloud.Adaptive.FirstP0700
import Cloud.Adaptive.FirstP0701
import Cloud.Adaptive.FirstP0702
import Cloud.Adaptive.FirstP0703

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstG21
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703]
theorem sound : Good fifth0View firstAdaptiveView ids :=
  (good_cons (FirstP0672.sound) (good_cons (FirstP0673.sound) (good_cons (FirstP0674.sound) (good_cons (FirstP0675.sound) (good_cons (FirstP0676.sound) (good_cons (FirstP0677.sound) (good_cons (FirstP0678.sound) (good_cons (FirstP0679.sound) (good_cons (FirstP0680.sound) (good_cons (FirstP0681.sound) (good_cons (FirstP0682.sound) (good_cons (FirstP0683.sound) (good_cons (FirstP0684.sound) (good_cons (FirstP0685.sound) (good_cons (FirstP0686.sound) (good_cons (FirstP0687.sound) (good_cons (FirstP0688.sound) (good_cons (FirstP0689.sound) (good_cons (FirstP0690.sound) (good_cons (FirstP0691.sound) (good_cons (FirstP0692.sound) (good_cons (FirstP0693.sound) (good_cons (FirstP0694.sound) (good_cons (FirstP0695.sound) (good_cons (FirstP0696.sound) (good_cons (FirstP0697.sound) (good_cons (FirstP0698.sound) (good_cons (FirstP0699.sound) (good_cons (FirstP0700.sound) (good_cons (FirstP0701.sound) (good_cons (FirstP0702.sound) (good_cons (FirstP0703.sound) (good_nil fifth0View firstAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.FirstG21
