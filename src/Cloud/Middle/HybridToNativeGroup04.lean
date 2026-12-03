import Cloud.Middle.HybridToNative0128
import Cloud.Middle.HybridToNative0129
import Cloud.Middle.HybridToNative0130
import Cloud.Middle.HybridToNative0131
import Cloud.Middle.HybridToNative0132
import Cloud.Middle.HybridToNative0133
import Cloud.Middle.HybridToNative0134
import Cloud.Middle.HybridToNative0135
import Cloud.Middle.HybridToNative0136
import Cloud.Middle.HybridToNative0137
import Cloud.Middle.HybridToNative0138
import Cloud.Middle.HybridToNative0139
import Cloud.Middle.HybridToNative0140
import Cloud.Middle.HybridToNative0141
import Cloud.Middle.HybridToNative0142
import Cloud.Middle.HybridToNative0143
import Cloud.Middle.HybridToNative0144
import Cloud.Middle.HybridToNative0145
import Cloud.Middle.HybridToNative0146
import Cloud.Middle.HybridToNative0147
import Cloud.Middle.HybridToNative0148
import Cloud.Middle.HybridToNative0149
import Cloud.Middle.HybridToNative0150
import Cloud.Middle.HybridToNative0151
import Cloud.Middle.HybridToNative0152
import Cloud.Middle.HybridToNative0153
import Cloud.Middle.HybridToNative0154
import Cloud.Middle.HybridToNative0155
import Cloud.Middle.HybridToNative0156
import Cloud.Middle.HybridToNative0157
import Cloud.Middle.HybridToNative0158
import Cloud.Middle.HybridToNative0159
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup04
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 128 ≤ n) (hi : n < 160)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0128.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0129.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0130.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0131.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0132.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0133.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0134.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0135.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0136.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0137.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0138.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0139.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0140.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0141.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0142.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0143.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0144.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0145.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0146.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0147.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0148.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0149.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0150.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0151.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0152.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0153.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0154.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0155.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0156.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0157.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0158.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0159.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup04
