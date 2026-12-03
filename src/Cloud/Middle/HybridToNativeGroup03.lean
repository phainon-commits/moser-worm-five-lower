import Cloud.Middle.HybridToNative0096
import Cloud.Middle.HybridToNative0097
import Cloud.Middle.HybridToNative0098
import Cloud.Middle.HybridToNative0099
import Cloud.Middle.HybridToNative0100
import Cloud.Middle.HybridToNative0101
import Cloud.Middle.HybridToNative0102
import Cloud.Middle.HybridToNative0103
import Cloud.Middle.HybridToNative0104
import Cloud.Middle.HybridToNative0105
import Cloud.Middle.HybridToNative0106
import Cloud.Middle.HybridToNative0107
import Cloud.Middle.HybridToNative0108
import Cloud.Middle.HybridToNative0109
import Cloud.Middle.HybridToNative0110
import Cloud.Middle.HybridToNative0111
import Cloud.Middle.HybridToNative0112
import Cloud.Middle.HybridToNative0113
import Cloud.Middle.HybridToNative0114
import Cloud.Middle.HybridToNative0115
import Cloud.Middle.HybridToNative0116
import Cloud.Middle.HybridToNative0117
import Cloud.Middle.HybridToNative0118
import Cloud.Middle.HybridToNative0119
import Cloud.Middle.HybridToNative0120
import Cloud.Middle.HybridToNative0121
import Cloud.Middle.HybridToNative0122
import Cloud.Middle.HybridToNative0123
import Cloud.Middle.HybridToNative0124
import Cloud.Middle.HybridToNative0125
import Cloud.Middle.HybridToNative0126
import Cloud.Middle.HybridToNative0127
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup03
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 96 ≤ n) (hi : n < 128)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0096.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0097.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0098.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0099.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0100.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0101.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0102.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0103.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0104.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0105.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0106.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0107.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0108.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0109.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0110.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0111.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0112.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0113.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0114.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0115.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0116.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0117.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0118.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0119.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0120.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0121.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0122.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0123.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0124.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0125.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0126.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0127.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup03
