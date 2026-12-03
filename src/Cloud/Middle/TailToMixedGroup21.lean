import Cloud.Middle.TailToMixed0672
import Cloud.Middle.TailToMixed0673
import Cloud.Middle.TailToMixed0674
import Cloud.Middle.TailToMixed0675
import Cloud.Middle.TailToMixed0676
import Cloud.Middle.TailToMixed0677
import Cloud.Middle.TailToMixed0678
import Cloud.Middle.TailToMixed0679
import Cloud.Middle.TailToMixed0680
import Cloud.Middle.TailToMixed0681
import Cloud.Middle.TailToMixed0682
import Cloud.Middle.TailToMixed0683
import Cloud.Middle.TailToMixed0684
import Cloud.Middle.TailToMixed0685
import Cloud.Middle.TailToMixed0686
import Cloud.Middle.TailToMixed0687
import Cloud.Middle.TailToMixed0688
import Cloud.Middle.TailToMixed0689
import Cloud.Middle.TailToMixed0690
import Cloud.Middle.TailToMixed0691
import Cloud.Middle.TailToMixed0692
import Cloud.Middle.TailToMixed0693
import Cloud.Middle.TailToMixed0694
import Cloud.Middle.TailToMixed0695
import Cloud.Middle.TailToMixed0696
import Cloud.Middle.TailToMixed0697
import Cloud.Middle.TailToMixed0698
import Cloud.Middle.TailToMixed0699
import Cloud.Middle.TailToMixed0700
import Cloud.Middle.TailToMixed0701
import Cloud.Middle.TailToMixed0702
import Cloud.Middle.TailToMixed0703
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup21
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 672 ≤ n) (hi : n < 704)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0672.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0673.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0674.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0675.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0676.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0677.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0678.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0679.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0680.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0681.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0682.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0683.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0684.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0685.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0686.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0687.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0688.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0689.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0690.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0691.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0692.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0693.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0694.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0695.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0696.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0697.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0698.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0699.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0700.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0701.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0702.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0703.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup21
