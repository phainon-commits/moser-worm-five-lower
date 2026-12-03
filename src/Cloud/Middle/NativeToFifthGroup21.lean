import Cloud.Middle.NativeToFifth0672
import Cloud.Middle.NativeToFifth0673
import Cloud.Middle.NativeToFifth0674
import Cloud.Middle.NativeToFifth0675
import Cloud.Middle.NativeToFifth0676
import Cloud.Middle.NativeToFifth0677
import Cloud.Middle.NativeToFifth0678
import Cloud.Middle.NativeToFifth0679
import Cloud.Middle.NativeToFifth0680
import Cloud.Middle.NativeToFifth0681
import Cloud.Middle.NativeToFifth0682
import Cloud.Middle.NativeToFifth0683
import Cloud.Middle.NativeToFifth0684
import Cloud.Middle.NativeToFifth0685
import Cloud.Middle.NativeToFifth0686
import Cloud.Middle.NativeToFifth0687
import Cloud.Middle.NativeToFifth0688
import Cloud.Middle.NativeToFifth0689
import Cloud.Middle.NativeToFifth0690
import Cloud.Middle.NativeToFifth0691
import Cloud.Middle.NativeToFifth0692
import Cloud.Middle.NativeToFifth0693
import Cloud.Middle.NativeToFifth0694
import Cloud.Middle.NativeToFifth0695
import Cloud.Middle.NativeToFifth0696
import Cloud.Middle.NativeToFifth0697
import Cloud.Middle.NativeToFifth0698
import Cloud.Middle.NativeToFifth0699
import Cloud.Middle.NativeToFifth0700
import Cloud.Middle.NativeToFifth0701
import Cloud.Middle.NativeToFifth0702
import Cloud.Middle.NativeToFifth0703
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup21
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 672 ≤ n) (hi : n < 704)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0672.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0673.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0674.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0675.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0676.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0677.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0678.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0679.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0680.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0681.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0682.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0683.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0684.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0685.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0686.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0687.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0688.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0689.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0690.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0691.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0692.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0693.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0694.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0695.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0696.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0697.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0698.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0699.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0700.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0701.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0702.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0703.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup21
