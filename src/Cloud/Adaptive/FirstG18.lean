import Cloud.Adaptive.FirstP0576
import Cloud.Adaptive.FirstP0577
import Cloud.Adaptive.FirstP0578
import Cloud.Adaptive.FirstP0579
import Cloud.Adaptive.FirstP0580
import Cloud.Adaptive.FirstP0581
import Cloud.Adaptive.FirstP0582
import Cloud.Adaptive.FirstP0583
import Cloud.Adaptive.FirstP0584
import Cloud.Adaptive.FirstP0585
import Cloud.Adaptive.FirstP0586
import Cloud.Adaptive.FirstP0587
import Cloud.Adaptive.FirstP0588
import Cloud.Adaptive.FirstP0589
import Cloud.Adaptive.FirstP0590
import Cloud.Adaptive.FirstP0591
import Cloud.Adaptive.FirstP0592
import Cloud.Adaptive.FirstP0593
import Cloud.Adaptive.FirstP0594
import Cloud.Adaptive.FirstP0595
import Cloud.Adaptive.FirstP0596
import Cloud.Adaptive.FirstP0597
import Cloud.Adaptive.FirstP0598
import Cloud.Adaptive.FirstP0599
import Cloud.Adaptive.FirstP0600
import Cloud.Adaptive.FirstP0601
import Cloud.Adaptive.FirstP0602
import Cloud.Adaptive.FirstP0603
import Cloud.Adaptive.FirstP0604
import Cloud.Adaptive.FirstP0605
import Cloud.Adaptive.FirstP0606
import Cloud.Adaptive.FirstP0607

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstG18
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607]
theorem sound : Good fifth0View firstAdaptiveView ids :=
  (good_cons (FirstP0576.sound) (good_cons (FirstP0577.sound) (good_cons (FirstP0578.sound) (good_cons (FirstP0579.sound) (good_cons (FirstP0580.sound) (good_cons (FirstP0581.sound) (good_cons (FirstP0582.sound) (good_cons (FirstP0583.sound) (good_cons (FirstP0584.sound) (good_cons (FirstP0585.sound) (good_cons (FirstP0586.sound) (good_cons (FirstP0587.sound) (good_cons (FirstP0588.sound) (good_cons (FirstP0589.sound) (good_cons (FirstP0590.sound) (good_cons (FirstP0591.sound) (good_cons (FirstP0592.sound) (good_cons (FirstP0593.sound) (good_cons (FirstP0594.sound) (good_cons (FirstP0595.sound) (good_cons (FirstP0596.sound) (good_cons (FirstP0597.sound) (good_cons (FirstP0598.sound) (good_cons (FirstP0599.sound) (good_cons (FirstP0600.sound) (good_cons (FirstP0601.sound) (good_cons (FirstP0602.sound) (good_cons (FirstP0603.sound) (good_cons (FirstP0604.sound) (good_cons (FirstP0605.sound) (good_cons (FirstP0606.sound) (good_cons (FirstP0607.sound) (good_nil fifth0View firstAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.FirstG18
