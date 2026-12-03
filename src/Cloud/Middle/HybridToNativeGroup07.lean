import Cloud.Middle.HybridToNative0224
import Cloud.Middle.HybridToNative0225
import Cloud.Middle.HybridToNative0226
import Cloud.Middle.HybridToNative0227
import Cloud.Middle.HybridToNative0228
import Cloud.Middle.HybridToNative0229
import Cloud.Middle.HybridToNative0230
import Cloud.Middle.HybridToNative0231
import Cloud.Middle.HybridToNative0232
import Cloud.Middle.HybridToNative0233
import Cloud.Middle.HybridToNative0234
import Cloud.Middle.HybridToNative0235
import Cloud.Middle.HybridToNative0236
import Cloud.Middle.HybridToNative0237
import Cloud.Middle.HybridToNative0238
import Cloud.Middle.HybridToNative0239
import Cloud.Middle.HybridToNative0240
import Cloud.Middle.HybridToNative0241
import Cloud.Middle.HybridToNative0242
import Cloud.Middle.HybridToNative0243
import Cloud.Middle.HybridToNative0244
import Cloud.Middle.HybridToNative0245
import Cloud.Middle.HybridToNative0246
import Cloud.Middle.HybridToNative0247
import Cloud.Middle.HybridToNative0248
import Cloud.Middle.HybridToNative0249
import Cloud.Middle.HybridToNative0250
import Cloud.Middle.HybridToNative0251
import Cloud.Middle.HybridToNative0252
import Cloud.Middle.HybridToNative0253
import Cloud.Middle.HybridToNative0254
import Cloud.Middle.HybridToNative0255
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup07
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 224 ≤ n) (hi : n < 256)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0224.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0225.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0226.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0227.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0228.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0229.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0230.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0231.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0232.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0233.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0234.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0235.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0236.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0237.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0238.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0239.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0240.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0241.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0242.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0243.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0244.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0245.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0246.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0247.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0248.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0249.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0250.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0251.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0252.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0253.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0254.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0255.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup07
