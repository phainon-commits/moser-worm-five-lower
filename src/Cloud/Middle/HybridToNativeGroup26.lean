import Cloud.Middle.HybridToNative0832
import Cloud.Middle.HybridToNative0833
import Cloud.Middle.HybridToNative0834
import Cloud.Middle.HybridToNative0835
import Cloud.Middle.HybridToNative0836
import Cloud.Middle.HybridToNative0837
import Cloud.Middle.HybridToNative0838
import Cloud.Middle.HybridToNative0839
import Cloud.Middle.HybridToNative0840
import Cloud.Middle.HybridToNative0841
import Cloud.Middle.HybridToNative0842
import Cloud.Middle.HybridToNative0843
import Cloud.Middle.HybridToNative0844
import Cloud.Middle.HybridToNative0845
import Cloud.Middle.HybridToNative0846
import Cloud.Middle.HybridToNative0847
import Cloud.Middle.HybridToNative0848
import Cloud.Middle.HybridToNative0849
import Cloud.Middle.HybridToNative0850
import Cloud.Middle.HybridToNative0851
import Cloud.Middle.HybridToNative0852
import Cloud.Middle.HybridToNative0853
import Cloud.Middle.HybridToNative0854
import Cloud.Middle.HybridToNative0855
import Cloud.Middle.HybridToNative0856
import Cloud.Middle.HybridToNative0857
import Cloud.Middle.HybridToNative0858
import Cloud.Middle.HybridToNative0859
import Cloud.Middle.HybridToNative0860
import Cloud.Middle.HybridToNative0861
import Cloud.Middle.HybridToNative0862
import Cloud.Middle.HybridToNative0863
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup26
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 832 ≤ n) (hi : n < 864)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0832.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0833.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0834.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0835.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0836.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0837.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0838.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0839.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0840.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0841.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0842.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0843.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0844.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0845.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0846.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0847.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0848.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0849.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0850.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0851.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0852.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0853.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0854.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0855.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0856.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0857.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0858.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0859.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0860.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0861.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0862.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0863.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup26
