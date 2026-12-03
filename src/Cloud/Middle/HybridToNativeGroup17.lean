import Cloud.Middle.HybridToNative0544
import Cloud.Middle.HybridToNative0545
import Cloud.Middle.HybridToNative0546
import Cloud.Middle.HybridToNative0547
import Cloud.Middle.HybridToNative0548
import Cloud.Middle.HybridToNative0549
import Cloud.Middle.HybridToNative0550
import Cloud.Middle.HybridToNative0551
import Cloud.Middle.HybridToNative0552
import Cloud.Middle.HybridToNative0553
import Cloud.Middle.HybridToNative0554
import Cloud.Middle.HybridToNative0555
import Cloud.Middle.HybridToNative0556
import Cloud.Middle.HybridToNative0557
import Cloud.Middle.HybridToNative0558
import Cloud.Middle.HybridToNative0559
import Cloud.Middle.HybridToNative0560
import Cloud.Middle.HybridToNative0561
import Cloud.Middle.HybridToNative0562
import Cloud.Middle.HybridToNative0563
import Cloud.Middle.HybridToNative0564
import Cloud.Middle.HybridToNative0565
import Cloud.Middle.HybridToNative0566
import Cloud.Middle.HybridToNative0567
import Cloud.Middle.HybridToNative0568
import Cloud.Middle.HybridToNative0569
import Cloud.Middle.HybridToNative0570
import Cloud.Middle.HybridToNative0571
import Cloud.Middle.HybridToNative0572
import Cloud.Middle.HybridToNative0573
import Cloud.Middle.HybridToNative0574
import Cloud.Middle.HybridToNative0575
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup17
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 544 ≤ n) (hi : n < 576)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0544.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0545.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0546.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0547.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0548.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0549.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0550.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0551.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0552.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0553.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0554.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0555.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0556.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0557.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0558.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0559.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0560.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0561.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0562.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0563.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0564.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0565.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0566.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0567.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0568.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0569.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0570.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0571.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0572.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0573.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0574.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0575.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup17
