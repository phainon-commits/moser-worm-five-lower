import Cloud.Middle.HybridToNative0672
import Cloud.Middle.HybridToNative0673
import Cloud.Middle.HybridToNative0674
import Cloud.Middle.HybridToNative0675
import Cloud.Middle.HybridToNative0676
import Cloud.Middle.HybridToNative0677
import Cloud.Middle.HybridToNative0678
import Cloud.Middle.HybridToNative0679
import Cloud.Middle.HybridToNative0680
import Cloud.Middle.HybridToNative0681
import Cloud.Middle.HybridToNative0682
import Cloud.Middle.HybridToNative0683
import Cloud.Middle.HybridToNative0684
import Cloud.Middle.HybridToNative0685
import Cloud.Middle.HybridToNative0686
import Cloud.Middle.HybridToNative0687
import Cloud.Middle.HybridToNative0688
import Cloud.Middle.HybridToNative0689
import Cloud.Middle.HybridToNative0690
import Cloud.Middle.HybridToNative0691
import Cloud.Middle.HybridToNative0692
import Cloud.Middle.HybridToNative0693
import Cloud.Middle.HybridToNative0694
import Cloud.Middle.HybridToNative0695
import Cloud.Middle.HybridToNative0696
import Cloud.Middle.HybridToNative0697
import Cloud.Middle.HybridToNative0698
import Cloud.Middle.HybridToNative0699
import Cloud.Middle.HybridToNative0700
import Cloud.Middle.HybridToNative0701
import Cloud.Middle.HybridToNative0702
import Cloud.Middle.HybridToNative0703
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup21
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 672 ≤ n) (hi : n < 704)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0672.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0673.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0674.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0675.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0676.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0677.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0678.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0679.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0680.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0681.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0682.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0683.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0684.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0685.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0686.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0687.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0688.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0689.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0690.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0691.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0692.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0693.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0694.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0695.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0696.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0697.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0698.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0699.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0700.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0701.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0702.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0703.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup21
