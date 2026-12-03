import Cloud.Middle.TailToMixed0544
import Cloud.Middle.TailToMixed0545
import Cloud.Middle.TailToMixed0546
import Cloud.Middle.TailToMixed0547
import Cloud.Middle.TailToMixed0548
import Cloud.Middle.TailToMixed0549
import Cloud.Middle.TailToMixed0550
import Cloud.Middle.TailToMixed0551
import Cloud.Middle.TailToMixed0552
import Cloud.Middle.TailToMixed0553
import Cloud.Middle.TailToMixed0554
import Cloud.Middle.TailToMixed0555
import Cloud.Middle.TailToMixed0556
import Cloud.Middle.TailToMixed0557
import Cloud.Middle.TailToMixed0558
import Cloud.Middle.TailToMixed0559
import Cloud.Middle.TailToMixed0560
import Cloud.Middle.TailToMixed0561
import Cloud.Middle.TailToMixed0562
import Cloud.Middle.TailToMixed0563
import Cloud.Middle.TailToMixed0564
import Cloud.Middle.TailToMixed0565
import Cloud.Middle.TailToMixed0566
import Cloud.Middle.TailToMixed0567
import Cloud.Middle.TailToMixed0568
import Cloud.Middle.TailToMixed0569
import Cloud.Middle.TailToMixed0570
import Cloud.Middle.TailToMixed0571
import Cloud.Middle.TailToMixed0572
import Cloud.Middle.TailToMixed0573
import Cloud.Middle.TailToMixed0574
import Cloud.Middle.TailToMixed0575
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup17
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 544 ≤ n) (hi : n < 576)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0544.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0545.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0546.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0547.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0548.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0549.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0550.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0551.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0552.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0553.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0554.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0555.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0556.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0557.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0558.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0559.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0560.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0561.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0562.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0563.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0564.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0565.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0566.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0567.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0568.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0569.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0570.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0571.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0572.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0573.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0574.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0575.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup17
