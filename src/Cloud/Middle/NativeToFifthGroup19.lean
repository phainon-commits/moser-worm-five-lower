import Cloud.Middle.NativeToFifth0608
import Cloud.Middle.NativeToFifth0609
import Cloud.Middle.NativeToFifth0610
import Cloud.Middle.NativeToFifth0611
import Cloud.Middle.NativeToFifth0612
import Cloud.Middle.NativeToFifth0613
import Cloud.Middle.NativeToFifth0614
import Cloud.Middle.NativeToFifth0615
import Cloud.Middle.NativeToFifth0616
import Cloud.Middle.NativeToFifth0617
import Cloud.Middle.NativeToFifth0618
import Cloud.Middle.NativeToFifth0619
import Cloud.Middle.NativeToFifth0620
import Cloud.Middle.NativeToFifth0621
import Cloud.Middle.NativeToFifth0622
import Cloud.Middle.NativeToFifth0623
import Cloud.Middle.NativeToFifth0624
import Cloud.Middle.NativeToFifth0625
import Cloud.Middle.NativeToFifth0626
import Cloud.Middle.NativeToFifth0627
import Cloud.Middle.NativeToFifth0628
import Cloud.Middle.NativeToFifth0629
import Cloud.Middle.NativeToFifth0630
import Cloud.Middle.NativeToFifth0631
import Cloud.Middle.NativeToFifth0632
import Cloud.Middle.NativeToFifth0633
import Cloud.Middle.NativeToFifth0634
import Cloud.Middle.NativeToFifth0635
import Cloud.Middle.NativeToFifth0636
import Cloud.Middle.NativeToFifth0637
import Cloud.Middle.NativeToFifth0638
import Cloud.Middle.NativeToFifth0639
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup19
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 608 ≤ n) (hi : n < 640)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0608.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0609.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0610.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0611.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0612.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0613.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0614.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0615.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0616.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0617.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0618.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0619.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0620.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0621.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0622.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0623.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0624.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0625.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0626.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0627.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0628.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0629.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0630.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0631.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0632.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0633.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0634.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0635.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0636.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0637.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0638.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0639.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup19
