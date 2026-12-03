import Cloud.Middle.HybridToNative0928
import Cloud.Middle.HybridToNative0929
import Cloud.Middle.HybridToNative0930
import Cloud.Middle.HybridToNative0931
import Cloud.Middle.HybridToNative0932
import Cloud.Middle.HybridToNative0933
import Cloud.Middle.HybridToNative0934
import Cloud.Middle.HybridToNative0935
import Cloud.Middle.HybridToNative0936
import Cloud.Middle.HybridToNative0937
import Cloud.Middle.HybridToNative0938
import Cloud.Middle.HybridToNative0939
import Cloud.Middle.HybridToNative0940
import Cloud.Middle.HybridToNative0941
import Cloud.Middle.HybridToNative0942
import Cloud.Middle.HybridToNative0943
import Cloud.Middle.HybridToNative0944
import Cloud.Middle.HybridToNative0945
import Cloud.Middle.HybridToNative0946
import Cloud.Middle.HybridToNative0947
import Cloud.Middle.HybridToNative0948
import Cloud.Middle.HybridToNative0949
import Cloud.Middle.HybridToNative0950
import Cloud.Middle.HybridToNative0951
import Cloud.Middle.HybridToNative0952
import Cloud.Middle.HybridToNative0953
import Cloud.Middle.HybridToNative0954
import Cloud.Middle.HybridToNative0955
import Cloud.Middle.HybridToNative0956
import Cloud.Middle.HybridToNative0957
import Cloud.Middle.HybridToNative0958
import Cloud.Middle.HybridToNative0959
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup29
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 928 ≤ n) (hi : n < 960)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0928.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0929.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0930.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0931.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0932.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0933.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0934.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0935.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0936.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0937.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0938.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0939.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0940.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0941.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0942.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0943.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0944.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0945.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0946.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0947.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0948.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0949.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0950.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0951.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0952.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0953.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0954.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0955.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0956.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0957.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0958.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0959.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup29
