import Cloud.Middle.HybridToNative0416
import Cloud.Middle.HybridToNative0417
import Cloud.Middle.HybridToNative0418
import Cloud.Middle.HybridToNative0419
import Cloud.Middle.HybridToNative0420
import Cloud.Middle.HybridToNative0421
import Cloud.Middle.HybridToNative0422
import Cloud.Middle.HybridToNative0423
import Cloud.Middle.HybridToNative0424
import Cloud.Middle.HybridToNative0425
import Cloud.Middle.HybridToNative0426
import Cloud.Middle.HybridToNative0427
import Cloud.Middle.HybridToNative0428
import Cloud.Middle.HybridToNative0429
import Cloud.Middle.HybridToNative0430
import Cloud.Middle.HybridToNative0431
import Cloud.Middle.HybridToNative0432
import Cloud.Middle.HybridToNative0433
import Cloud.Middle.HybridToNative0434
import Cloud.Middle.HybridToNative0435
import Cloud.Middle.HybridToNative0436
import Cloud.Middle.HybridToNative0437
import Cloud.Middle.HybridToNative0438
import Cloud.Middle.HybridToNative0439
import Cloud.Middle.HybridToNative0440
import Cloud.Middle.HybridToNative0441
import Cloud.Middle.HybridToNative0442
import Cloud.Middle.HybridToNative0443
import Cloud.Middle.HybridToNative0444
import Cloud.Middle.HybridToNative0445
import Cloud.Middle.HybridToNative0446
import Cloud.Middle.HybridToNative0447
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup13
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 416 ≤ n) (hi : n < 448)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0416.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0417.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0418.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0419.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0420.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0421.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0422.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0423.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0424.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0425.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0426.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0427.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0428.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0429.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0430.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0431.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0432.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0433.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0434.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0435.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0436.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0437.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0438.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0439.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0440.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0441.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0442.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0443.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0444.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0445.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0446.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0447.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup13
