import Cloud.Adaptive.TailP0576
import Cloud.Adaptive.TailP0577
import Cloud.Adaptive.TailP0578
import Cloud.Adaptive.TailP0579
import Cloud.Adaptive.TailP0580
import Cloud.Adaptive.TailP0581
import Cloud.Adaptive.TailP0582
import Cloud.Adaptive.TailP0583
import Cloud.Adaptive.TailP0584
import Cloud.Adaptive.TailP0585
import Cloud.Adaptive.TailP0586
import Cloud.Adaptive.TailP0587
import Cloud.Adaptive.TailP0588
import Cloud.Adaptive.TailP0589
import Cloud.Adaptive.TailP0590
import Cloud.Adaptive.TailP0591
import Cloud.Adaptive.TailP0592
import Cloud.Adaptive.TailP0593
import Cloud.Adaptive.TailP0594
import Cloud.Adaptive.TailP0595
import Cloud.Adaptive.TailP0596
import Cloud.Adaptive.TailP0597
import Cloud.Adaptive.TailP0598
import Cloud.Adaptive.TailP0599
import Cloud.Adaptive.TailP0600
import Cloud.Adaptive.TailP0601
import Cloud.Adaptive.TailP0602
import Cloud.Adaptive.TailP0603
import Cloud.Adaptive.TailP0604
import Cloud.Adaptive.TailP0605
import Cloud.Adaptive.TailP0606
import Cloud.Adaptive.TailP0607

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG18
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0576.sound) (good_cons (TailP0577.sound) (good_cons (TailP0578.sound) (good_cons (TailP0579.sound) (good_cons (TailP0580.sound) (good_cons (TailP0581.sound) (good_cons (TailP0582.sound) (good_cons (TailP0583.sound) (good_cons (TailP0584.sound) (good_cons (TailP0585.sound) (good_cons (TailP0586.sound) (good_cons (TailP0587.sound) (good_cons (TailP0588.sound) (good_cons (TailP0589.sound) (good_cons (TailP0590.sound) (good_cons (TailP0591.sound) (good_cons (TailP0592.sound) (good_cons (TailP0593.sound) (good_cons (TailP0594.sound) (good_cons (TailP0595.sound) (good_cons (TailP0596.sound) (good_cons (TailP0597.sound) (good_cons (TailP0598.sound) (good_cons (TailP0599.sound) (good_cons (TailP0600.sound) (good_cons (TailP0601.sound) (good_cons (TailP0602.sound) (good_cons (TailP0603.sound) (good_cons (TailP0604.sound) (good_cons (TailP0605.sound) (good_cons (TailP0606.sound) (good_cons (TailP0607.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG18
