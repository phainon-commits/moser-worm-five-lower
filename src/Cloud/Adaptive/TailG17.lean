import Cloud.Adaptive.TailP0544
import Cloud.Adaptive.TailP0545
import Cloud.Adaptive.TailP0546
import Cloud.Adaptive.TailP0547
import Cloud.Adaptive.TailP0548
import Cloud.Adaptive.TailP0549
import Cloud.Adaptive.TailP0550
import Cloud.Adaptive.TailP0551
import Cloud.Adaptive.TailP0552
import Cloud.Adaptive.TailP0553
import Cloud.Adaptive.TailP0554
import Cloud.Adaptive.TailP0555
import Cloud.Adaptive.TailP0556
import Cloud.Adaptive.TailP0557
import Cloud.Adaptive.TailP0558
import Cloud.Adaptive.TailP0559
import Cloud.Adaptive.TailP0560
import Cloud.Adaptive.TailP0561
import Cloud.Adaptive.TailP0562
import Cloud.Adaptive.TailP0563
import Cloud.Adaptive.TailP0564
import Cloud.Adaptive.TailP0565
import Cloud.Adaptive.TailP0566
import Cloud.Adaptive.TailP0567
import Cloud.Adaptive.TailP0568
import Cloud.Adaptive.TailP0569
import Cloud.Adaptive.TailP0570
import Cloud.Adaptive.TailP0571
import Cloud.Adaptive.TailP0572
import Cloud.Adaptive.TailP0573
import Cloud.Adaptive.TailP0574
import Cloud.Adaptive.TailP0575

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG17
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0544.sound) (good_cons (TailP0545.sound) (good_cons (TailP0546.sound) (good_cons (TailP0547.sound) (good_cons (TailP0548.sound) (good_cons (TailP0549.sound) (good_cons (TailP0550.sound) (good_cons (TailP0551.sound) (good_cons (TailP0552.sound) (good_cons (TailP0553.sound) (good_cons (TailP0554.sound) (good_cons (TailP0555.sound) (good_cons (TailP0556.sound) (good_cons (TailP0557.sound) (good_cons (TailP0558.sound) (good_cons (TailP0559.sound) (good_cons (TailP0560.sound) (good_cons (TailP0561.sound) (good_cons (TailP0562.sound) (good_cons (TailP0563.sound) (good_cons (TailP0564.sound) (good_cons (TailP0565.sound) (good_cons (TailP0566.sound) (good_cons (TailP0567.sound) (good_cons (TailP0568.sound) (good_cons (TailP0569.sound) (good_cons (TailP0570.sound) (good_cons (TailP0571.sound) (good_cons (TailP0572.sound) (good_cons (TailP0573.sound) (good_cons (TailP0574.sound) (good_cons (TailP0575.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG17
