import Cloud.Middle.HybridToNative0384
import Cloud.Middle.HybridToNative0385
import Cloud.Middle.HybridToNative0386
import Cloud.Middle.HybridToNative0387
import Cloud.Middle.HybridToNative0388
import Cloud.Middle.HybridToNative0389
import Cloud.Middle.HybridToNative0390
import Cloud.Middle.HybridToNative0391
import Cloud.Middle.HybridToNative0392
import Cloud.Middle.HybridToNative0393
import Cloud.Middle.HybridToNative0394
import Cloud.Middle.HybridToNative0395
import Cloud.Middle.HybridToNative0396
import Cloud.Middle.HybridToNative0397
import Cloud.Middle.HybridToNative0398
import Cloud.Middle.HybridToNative0399
import Cloud.Middle.HybridToNative0400
import Cloud.Middle.HybridToNative0401
import Cloud.Middle.HybridToNative0402
import Cloud.Middle.HybridToNative0403
import Cloud.Middle.HybridToNative0404
import Cloud.Middle.HybridToNative0405
import Cloud.Middle.HybridToNative0406
import Cloud.Middle.HybridToNative0407
import Cloud.Middle.HybridToNative0408
import Cloud.Middle.HybridToNative0409
import Cloud.Middle.HybridToNative0410
import Cloud.Middle.HybridToNative0411
import Cloud.Middle.HybridToNative0412
import Cloud.Middle.HybridToNative0413
import Cloud.Middle.HybridToNative0414
import Cloud.Middle.HybridToNative0415
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup12
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 384 ≤ n) (hi : n < 416)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0384.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0385.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0386.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0387.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0388.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0389.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0390.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0391.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0392.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0393.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0394.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0395.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0396.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0397.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0398.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0399.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0400.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0401.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0402.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0403.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0404.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0405.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0406.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0407.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0408.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0409.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0410.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0411.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0412.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0413.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0414.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0415.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup12
