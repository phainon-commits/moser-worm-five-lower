import Cloud.Middle.HybridToNative0064
import Cloud.Middle.HybridToNative0065
import Cloud.Middle.HybridToNative0066
import Cloud.Middle.HybridToNative0067
import Cloud.Middle.HybridToNative0068
import Cloud.Middle.HybridToNative0069
import Cloud.Middle.HybridToNative0070
import Cloud.Middle.HybridToNative0071
import Cloud.Middle.HybridToNative0072
import Cloud.Middle.HybridToNative0073
import Cloud.Middle.HybridToNative0074
import Cloud.Middle.HybridToNative0075
import Cloud.Middle.HybridToNative0076
import Cloud.Middle.HybridToNative0077
import Cloud.Middle.HybridToNative0078
import Cloud.Middle.HybridToNative0079
import Cloud.Middle.HybridToNative0080
import Cloud.Middle.HybridToNative0081
import Cloud.Middle.HybridToNative0082
import Cloud.Middle.HybridToNative0083
import Cloud.Middle.HybridToNative0084
import Cloud.Middle.HybridToNative0085
import Cloud.Middle.HybridToNative0086
import Cloud.Middle.HybridToNative0087
import Cloud.Middle.HybridToNative0088
import Cloud.Middle.HybridToNative0089
import Cloud.Middle.HybridToNative0090
import Cloud.Middle.HybridToNative0091
import Cloud.Middle.HybridToNative0092
import Cloud.Middle.HybridToNative0093
import Cloud.Middle.HybridToNative0094
import Cloud.Middle.HybridToNative0095
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup02
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 64 ≤ n) (hi : n < 96)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0064.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0065.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0066.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0067.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0068.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0069.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0070.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0071.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0072.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0073.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0074.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0075.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0076.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0077.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0078.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0079.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0080.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0081.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0082.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0083.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0084.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0085.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0086.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0087.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0088.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0089.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0090.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0091.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0092.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0093.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0094.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0095.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup02
