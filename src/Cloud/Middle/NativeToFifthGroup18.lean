import Cloud.Middle.NativeToFifth0576
import Cloud.Middle.NativeToFifth0577
import Cloud.Middle.NativeToFifth0578
import Cloud.Middle.NativeToFifth0579
import Cloud.Middle.NativeToFifth0580
import Cloud.Middle.NativeToFifth0581
import Cloud.Middle.NativeToFifth0582
import Cloud.Middle.NativeToFifth0583
import Cloud.Middle.NativeToFifth0584
import Cloud.Middle.NativeToFifth0585
import Cloud.Middle.NativeToFifth0586
import Cloud.Middle.NativeToFifth0587
import Cloud.Middle.NativeToFifth0588
import Cloud.Middle.NativeToFifth0589
import Cloud.Middle.NativeToFifth0590
import Cloud.Middle.NativeToFifth0591
import Cloud.Middle.NativeToFifth0592
import Cloud.Middle.NativeToFifth0593
import Cloud.Middle.NativeToFifth0594
import Cloud.Middle.NativeToFifth0595
import Cloud.Middle.NativeToFifth0596
import Cloud.Middle.NativeToFifth0597
import Cloud.Middle.NativeToFifth0598
import Cloud.Middle.NativeToFifth0599
import Cloud.Middle.NativeToFifth0600
import Cloud.Middle.NativeToFifth0601
import Cloud.Middle.NativeToFifth0602
import Cloud.Middle.NativeToFifth0603
import Cloud.Middle.NativeToFifth0604
import Cloud.Middle.NativeToFifth0605
import Cloud.Middle.NativeToFifth0606
import Cloud.Middle.NativeToFifth0607
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup18
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 576 ≤ n) (hi : n < 608)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0576.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0577.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0578.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0579.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0580.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0581.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0582.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0583.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0584.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0585.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0586.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0587.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0588.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0589.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0590.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0591.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0592.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0593.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0594.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0595.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0596.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0597.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0598.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0599.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0600.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0601.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0602.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0603.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0604.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0605.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0606.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0607.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup18
