import Cloud.Adaptive.TailP0640
import Cloud.Adaptive.TailP0641
import Cloud.Adaptive.TailP0642
import Cloud.Adaptive.TailP0643
import Cloud.Adaptive.TailP0644
import Cloud.Adaptive.TailP0645
import Cloud.Adaptive.TailP0646
import Cloud.Adaptive.TailP0647
import Cloud.Adaptive.TailP0648
import Cloud.Adaptive.TailP0649
import Cloud.Adaptive.TailP0650
import Cloud.Adaptive.TailP0651
import Cloud.Adaptive.TailP0652
import Cloud.Adaptive.TailP0653
import Cloud.Adaptive.TailP0654
import Cloud.Adaptive.TailP0655
import Cloud.Adaptive.TailP0656
import Cloud.Adaptive.TailP0657
import Cloud.Adaptive.TailP0658
import Cloud.Adaptive.TailP0659
import Cloud.Adaptive.TailP0660
import Cloud.Adaptive.TailP0661
import Cloud.Adaptive.TailP0662
import Cloud.Adaptive.TailP0663
import Cloud.Adaptive.TailP0664
import Cloud.Adaptive.TailP0665
import Cloud.Adaptive.TailP0666
import Cloud.Adaptive.TailP0667
import Cloud.Adaptive.TailP0668
import Cloud.Adaptive.TailP0669
import Cloud.Adaptive.TailP0670
import Cloud.Adaptive.TailP0671

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG20
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0640.sound) (good_cons (TailP0641.sound) (good_cons (TailP0642.sound) (good_cons (TailP0643.sound) (good_cons (TailP0644.sound) (good_cons (TailP0645.sound) (good_cons (TailP0646.sound) (good_cons (TailP0647.sound) (good_cons (TailP0648.sound) (good_cons (TailP0649.sound) (good_cons (TailP0650.sound) (good_cons (TailP0651.sound) (good_cons (TailP0652.sound) (good_cons (TailP0653.sound) (good_cons (TailP0654.sound) (good_cons (TailP0655.sound) (good_cons (TailP0656.sound) (good_cons (TailP0657.sound) (good_cons (TailP0658.sound) (good_cons (TailP0659.sound) (good_cons (TailP0660.sound) (good_cons (TailP0661.sound) (good_cons (TailP0662.sound) (good_cons (TailP0663.sound) (good_cons (TailP0664.sound) (good_cons (TailP0665.sound) (good_cons (TailP0666.sound) (good_cons (TailP0667.sound) (good_cons (TailP0668.sound) (good_cons (TailP0669.sound) (good_cons (TailP0670.sound) (good_cons (TailP0671.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG20
