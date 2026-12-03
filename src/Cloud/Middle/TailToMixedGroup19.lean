import Cloud.Middle.TailToMixed0608
import Cloud.Middle.TailToMixed0609
import Cloud.Middle.TailToMixed0610
import Cloud.Middle.TailToMixed0611
import Cloud.Middle.TailToMixed0612
import Cloud.Middle.TailToMixed0613
import Cloud.Middle.TailToMixed0614
import Cloud.Middle.TailToMixed0615
import Cloud.Middle.TailToMixed0616
import Cloud.Middle.TailToMixed0617
import Cloud.Middle.TailToMixed0618
import Cloud.Middle.TailToMixed0619
import Cloud.Middle.TailToMixed0620
import Cloud.Middle.TailToMixed0621
import Cloud.Middle.TailToMixed0622
import Cloud.Middle.TailToMixed0623
import Cloud.Middle.TailToMixed0624
import Cloud.Middle.TailToMixed0625
import Cloud.Middle.TailToMixed0626
import Cloud.Middle.TailToMixed0627
import Cloud.Middle.TailToMixed0628
import Cloud.Middle.TailToMixed0629
import Cloud.Middle.TailToMixed0630
import Cloud.Middle.TailToMixed0631
import Cloud.Middle.TailToMixed0632
import Cloud.Middle.TailToMixed0633
import Cloud.Middle.TailToMixed0634
import Cloud.Middle.TailToMixed0635
import Cloud.Middle.TailToMixed0636
import Cloud.Middle.TailToMixed0637
import Cloud.Middle.TailToMixed0638
import Cloud.Middle.TailToMixed0639
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup19
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 608 ≤ n) (hi : n < 640)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0608.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0609.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0610.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0611.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0612.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0613.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0614.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0615.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0616.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0617.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0618.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0619.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0620.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0621.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0622.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0623.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0624.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0625.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0626.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0627.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0628.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0629.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0630.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0631.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0632.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0633.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0634.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0635.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0636.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0637.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0638.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0639.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup19
