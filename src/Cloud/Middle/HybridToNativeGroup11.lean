import Cloud.Middle.HybridToNative0352
import Cloud.Middle.HybridToNative0353
import Cloud.Middle.HybridToNative0354
import Cloud.Middle.HybridToNative0355
import Cloud.Middle.HybridToNative0356
import Cloud.Middle.HybridToNative0357
import Cloud.Middle.HybridToNative0358
import Cloud.Middle.HybridToNative0359
import Cloud.Middle.HybridToNative0360
import Cloud.Middle.HybridToNative0361
import Cloud.Middle.HybridToNative0362
import Cloud.Middle.HybridToNative0363
import Cloud.Middle.HybridToNative0364
import Cloud.Middle.HybridToNative0365
import Cloud.Middle.HybridToNative0366
import Cloud.Middle.HybridToNative0367
import Cloud.Middle.HybridToNative0368
import Cloud.Middle.HybridToNative0369
import Cloud.Middle.HybridToNative0370
import Cloud.Middle.HybridToNative0371
import Cloud.Middle.HybridToNative0372
import Cloud.Middle.HybridToNative0373
import Cloud.Middle.HybridToNative0374
import Cloud.Middle.HybridToNative0375
import Cloud.Middle.HybridToNative0376
import Cloud.Middle.HybridToNative0377
import Cloud.Middle.HybridToNative0378
import Cloud.Middle.HybridToNative0379
import Cloud.Middle.HybridToNative0380
import Cloud.Middle.HybridToNative0381
import Cloud.Middle.HybridToNative0382
import Cloud.Middle.HybridToNative0383
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup11
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 352 ≤ n) (hi : n < 384)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0352.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0353.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0354.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0355.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0356.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0357.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0358.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0359.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0360.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0361.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0362.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0363.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0364.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0365.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0366.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0367.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0368.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0369.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0370.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0371.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0372.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0373.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0374.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0375.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0376.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0377.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0378.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0379.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0380.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0381.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0382.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0383.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup11
