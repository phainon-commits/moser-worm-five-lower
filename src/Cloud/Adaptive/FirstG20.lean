import Cloud.Adaptive.FirstP0640
import Cloud.Adaptive.FirstP0641
import Cloud.Adaptive.FirstP0642
import Cloud.Adaptive.FirstP0643
import Cloud.Adaptive.FirstP0644
import Cloud.Adaptive.FirstP0645
import Cloud.Adaptive.FirstP0646
import Cloud.Adaptive.FirstP0647
import Cloud.Adaptive.FirstP0648
import Cloud.Adaptive.FirstP0649
import Cloud.Adaptive.FirstP0650
import Cloud.Adaptive.FirstP0651
import Cloud.Adaptive.FirstP0652
import Cloud.Adaptive.FirstP0653
import Cloud.Adaptive.FirstP0654
import Cloud.Adaptive.FirstP0655
import Cloud.Adaptive.FirstP0656
import Cloud.Adaptive.FirstP0657
import Cloud.Adaptive.FirstP0658
import Cloud.Adaptive.FirstP0659
import Cloud.Adaptive.FirstP0660
import Cloud.Adaptive.FirstP0661
import Cloud.Adaptive.FirstP0662
import Cloud.Adaptive.FirstP0663
import Cloud.Adaptive.FirstP0664
import Cloud.Adaptive.FirstP0665
import Cloud.Adaptive.FirstP0666
import Cloud.Adaptive.FirstP0667
import Cloud.Adaptive.FirstP0668
import Cloud.Adaptive.FirstP0669
import Cloud.Adaptive.FirstP0670
import Cloud.Adaptive.FirstP0671

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstG20
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671]
theorem sound : Good fifth0View firstAdaptiveView ids :=
  (good_cons (FirstP0640.sound) (good_cons (FirstP0641.sound) (good_cons (FirstP0642.sound) (good_cons (FirstP0643.sound) (good_cons (FirstP0644.sound) (good_cons (FirstP0645.sound) (good_cons (FirstP0646.sound) (good_cons (FirstP0647.sound) (good_cons (FirstP0648.sound) (good_cons (FirstP0649.sound) (good_cons (FirstP0650.sound) (good_cons (FirstP0651.sound) (good_cons (FirstP0652.sound) (good_cons (FirstP0653.sound) (good_cons (FirstP0654.sound) (good_cons (FirstP0655.sound) (good_cons (FirstP0656.sound) (good_cons (FirstP0657.sound) (good_cons (FirstP0658.sound) (good_cons (FirstP0659.sound) (good_cons (FirstP0660.sound) (good_cons (FirstP0661.sound) (good_cons (FirstP0662.sound) (good_cons (FirstP0663.sound) (good_cons (FirstP0664.sound) (good_cons (FirstP0665.sound) (good_cons (FirstP0666.sound) (good_cons (FirstP0667.sound) (good_cons (FirstP0668.sound) (good_cons (FirstP0669.sound) (good_cons (FirstP0670.sound) (good_cons (FirstP0671.sound) (good_nil fifth0View firstAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.FirstG20
