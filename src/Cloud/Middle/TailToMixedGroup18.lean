import Cloud.Middle.TailToMixed0576
import Cloud.Middle.TailToMixed0577
import Cloud.Middle.TailToMixed0578
import Cloud.Middle.TailToMixed0579
import Cloud.Middle.TailToMixed0580
import Cloud.Middle.TailToMixed0581
import Cloud.Middle.TailToMixed0582
import Cloud.Middle.TailToMixed0583
import Cloud.Middle.TailToMixed0584
import Cloud.Middle.TailToMixed0585
import Cloud.Middle.TailToMixed0586
import Cloud.Middle.TailToMixed0587
import Cloud.Middle.TailToMixed0588
import Cloud.Middle.TailToMixed0589
import Cloud.Middle.TailToMixed0590
import Cloud.Middle.TailToMixed0591
import Cloud.Middle.TailToMixed0592
import Cloud.Middle.TailToMixed0593
import Cloud.Middle.TailToMixed0594
import Cloud.Middle.TailToMixed0595
import Cloud.Middle.TailToMixed0596
import Cloud.Middle.TailToMixed0597
import Cloud.Middle.TailToMixed0598
import Cloud.Middle.TailToMixed0599
import Cloud.Middle.TailToMixed0600
import Cloud.Middle.TailToMixed0601
import Cloud.Middle.TailToMixed0602
import Cloud.Middle.TailToMixed0603
import Cloud.Middle.TailToMixed0604
import Cloud.Middle.TailToMixed0605
import Cloud.Middle.TailToMixed0606
import Cloud.Middle.TailToMixed0607
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup18
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 576 ≤ n) (hi : n < 608)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0576.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0577.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0578.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0579.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0580.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0581.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0582.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0583.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0584.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0585.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0586.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0587.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0588.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0589.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0590.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0591.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0592.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0593.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0594.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0595.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0596.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0597.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0598.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0599.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0600.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0601.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0602.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0603.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0604.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0605.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0606.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0607.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup18
