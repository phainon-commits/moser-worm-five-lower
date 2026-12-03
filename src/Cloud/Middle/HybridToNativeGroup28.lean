import Cloud.Middle.HybridToNative0896
import Cloud.Middle.HybridToNative0897
import Cloud.Middle.HybridToNative0898
import Cloud.Middle.HybridToNative0899
import Cloud.Middle.HybridToNative0900
import Cloud.Middle.HybridToNative0901
import Cloud.Middle.HybridToNative0902
import Cloud.Middle.HybridToNative0903
import Cloud.Middle.HybridToNative0904
import Cloud.Middle.HybridToNative0905
import Cloud.Middle.HybridToNative0906
import Cloud.Middle.HybridToNative0907
import Cloud.Middle.HybridToNative0908
import Cloud.Middle.HybridToNative0909
import Cloud.Middle.HybridToNative0910
import Cloud.Middle.HybridToNative0911
import Cloud.Middle.HybridToNative0912
import Cloud.Middle.HybridToNative0913
import Cloud.Middle.HybridToNative0914
import Cloud.Middle.HybridToNative0915
import Cloud.Middle.HybridToNative0916
import Cloud.Middle.HybridToNative0917
import Cloud.Middle.HybridToNative0918
import Cloud.Middle.HybridToNative0919
import Cloud.Middle.HybridToNative0920
import Cloud.Middle.HybridToNative0921
import Cloud.Middle.HybridToNative0922
import Cloud.Middle.HybridToNative0923
import Cloud.Middle.HybridToNative0924
import Cloud.Middle.HybridToNative0925
import Cloud.Middle.HybridToNative0926
import Cloud.Middle.HybridToNative0927
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 896 ≤ n) (hi : n < 928)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0896.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0897.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0898.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0899.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0900.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0901.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0902.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0903.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0904.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0905.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0906.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0907.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0908.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0909.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0910.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0911.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0912.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0913.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0914.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0915.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0916.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0917.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0918.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0919.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0920.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0921.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0922.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0923.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0924.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0925.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0926.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0927.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup28
