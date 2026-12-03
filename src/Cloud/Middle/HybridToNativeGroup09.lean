import Cloud.Middle.HybridToNative0288
import Cloud.Middle.HybridToNative0289
import Cloud.Middle.HybridToNative0290
import Cloud.Middle.HybridToNative0291
import Cloud.Middle.HybridToNative0292
import Cloud.Middle.HybridToNative0293
import Cloud.Middle.HybridToNative0294
import Cloud.Middle.HybridToNative0295
import Cloud.Middle.HybridToNative0296
import Cloud.Middle.HybridToNative0297
import Cloud.Middle.HybridToNative0298
import Cloud.Middle.HybridToNative0299
import Cloud.Middle.HybridToNative0300
import Cloud.Middle.HybridToNative0301
import Cloud.Middle.HybridToNative0302
import Cloud.Middle.HybridToNative0303
import Cloud.Middle.HybridToNative0304
import Cloud.Middle.HybridToNative0305
import Cloud.Middle.HybridToNative0306
import Cloud.Middle.HybridToNative0307
import Cloud.Middle.HybridToNative0308
import Cloud.Middle.HybridToNative0309
import Cloud.Middle.HybridToNative0310
import Cloud.Middle.HybridToNative0311
import Cloud.Middle.HybridToNative0312
import Cloud.Middle.HybridToNative0313
import Cloud.Middle.HybridToNative0314
import Cloud.Middle.HybridToNative0315
import Cloud.Middle.HybridToNative0316
import Cloud.Middle.HybridToNative0317
import Cloud.Middle.HybridToNative0318
import Cloud.Middle.HybridToNative0319
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup09
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 288 ≤ n) (hi : n < 320)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0288.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0289.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0290.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0291.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0292.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0293.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0294.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0295.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0296.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0297.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0298.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0299.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0300.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0301.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0302.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0303.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0304.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0305.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0306.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0307.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0308.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0309.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0310.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0311.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0312.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0313.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0314.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0315.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0316.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0317.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0318.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0319.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup09
