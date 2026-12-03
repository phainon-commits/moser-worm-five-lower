import Cloud.Middle.NativeToFifth0544
import Cloud.Middle.NativeToFifth0545
import Cloud.Middle.NativeToFifth0546
import Cloud.Middle.NativeToFifth0547
import Cloud.Middle.NativeToFifth0548
import Cloud.Middle.NativeToFifth0549
import Cloud.Middle.NativeToFifth0550
import Cloud.Middle.NativeToFifth0551
import Cloud.Middle.NativeToFifth0552
import Cloud.Middle.NativeToFifth0553
import Cloud.Middle.NativeToFifth0554
import Cloud.Middle.NativeToFifth0555
import Cloud.Middle.NativeToFifth0556
import Cloud.Middle.NativeToFifth0557
import Cloud.Middle.NativeToFifth0558
import Cloud.Middle.NativeToFifth0559
import Cloud.Middle.NativeToFifth0560
import Cloud.Middle.NativeToFifth0561
import Cloud.Middle.NativeToFifth0562
import Cloud.Middle.NativeToFifth0563
import Cloud.Middle.NativeToFifth0564
import Cloud.Middle.NativeToFifth0565
import Cloud.Middle.NativeToFifth0566
import Cloud.Middle.NativeToFifth0567
import Cloud.Middle.NativeToFifth0568
import Cloud.Middle.NativeToFifth0569
import Cloud.Middle.NativeToFifth0570
import Cloud.Middle.NativeToFifth0571
import Cloud.Middle.NativeToFifth0572
import Cloud.Middle.NativeToFifth0573
import Cloud.Middle.NativeToFifth0574
import Cloud.Middle.NativeToFifth0575
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup17
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 544 ≤ n) (hi : n < 576)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0544.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0545.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0546.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0547.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0548.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0549.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0550.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0551.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0552.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0553.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0554.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0555.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0556.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0557.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0558.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0559.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0560.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0561.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0562.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0563.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0564.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0565.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0566.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0567.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0568.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0569.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0570.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0571.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0572.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0573.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0574.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0575.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup17
