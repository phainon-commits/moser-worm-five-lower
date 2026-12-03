import Cloud.Middle.HybridToNative0864
import Cloud.Middle.HybridToNative0865
import Cloud.Middle.HybridToNative0866
import Cloud.Middle.HybridToNative0867
import Cloud.Middle.HybridToNative0868
import Cloud.Middle.HybridToNative0869
import Cloud.Middle.HybridToNative0870
import Cloud.Middle.HybridToNative0871
import Cloud.Middle.HybridToNative0872
import Cloud.Middle.HybridToNative0873
import Cloud.Middle.HybridToNative0874
import Cloud.Middle.HybridToNative0875
import Cloud.Middle.HybridToNative0876
import Cloud.Middle.HybridToNative0877
import Cloud.Middle.HybridToNative0878
import Cloud.Middle.HybridToNative0879
import Cloud.Middle.HybridToNative0880
import Cloud.Middle.HybridToNative0881
import Cloud.Middle.HybridToNative0882
import Cloud.Middle.HybridToNative0883
import Cloud.Middle.HybridToNative0884
import Cloud.Middle.HybridToNative0885
import Cloud.Middle.HybridToNative0886
import Cloud.Middle.HybridToNative0887
import Cloud.Middle.HybridToNative0888
import Cloud.Middle.HybridToNative0889
import Cloud.Middle.HybridToNative0890
import Cloud.Middle.HybridToNative0891
import Cloud.Middle.HybridToNative0892
import Cloud.Middle.HybridToNative0893
import Cloud.Middle.HybridToNative0894
import Cloud.Middle.HybridToNative0895
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup27
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 864 ≤ n) (hi : n < 896)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0864.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0865.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0866.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0867.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0868.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0869.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0870.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0871.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0872.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0873.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0874.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0875.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0876.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0877.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0878.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0879.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0880.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0881.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0882.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0883.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0884.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0885.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0886.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0887.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0888.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0889.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0890.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0891.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0892.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0893.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0894.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0895.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup27
