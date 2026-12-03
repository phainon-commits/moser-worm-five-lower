import Cloud.Middle.HybridToNative0480
import Cloud.Middle.HybridToNative0481
import Cloud.Middle.HybridToNative0482
import Cloud.Middle.HybridToNative0483
import Cloud.Middle.HybridToNative0484
import Cloud.Middle.HybridToNative0485
import Cloud.Middle.HybridToNative0486
import Cloud.Middle.HybridToNative0487
import Cloud.Middle.HybridToNative0488
import Cloud.Middle.HybridToNative0489
import Cloud.Middle.HybridToNative0490
import Cloud.Middle.HybridToNative0491
import Cloud.Middle.HybridToNative0492
import Cloud.Middle.HybridToNative0493
import Cloud.Middle.HybridToNative0494
import Cloud.Middle.HybridToNative0495
import Cloud.Middle.HybridToNative0496
import Cloud.Middle.HybridToNative0497
import Cloud.Middle.HybridToNative0498
import Cloud.Middle.HybridToNative0499
import Cloud.Middle.HybridToNative0500
import Cloud.Middle.HybridToNative0501
import Cloud.Middle.HybridToNative0502
import Cloud.Middle.HybridToNative0503
import Cloud.Middle.HybridToNative0504
import Cloud.Middle.HybridToNative0505
import Cloud.Middle.HybridToNative0506
import Cloud.Middle.HybridToNative0507
import Cloud.Middle.HybridToNative0508
import Cloud.Middle.HybridToNative0509
import Cloud.Middle.HybridToNative0510
import Cloud.Middle.HybridToNative0511
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup15
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 480 ≤ n) (hi : n < 512)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0480.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0481.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0482.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0483.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0484.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0485.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0486.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0487.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0488.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0489.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0490.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0491.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0492.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0493.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0494.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0495.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0496.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0497.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0498.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0499.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0500.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0501.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0502.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0503.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0504.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0505.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0506.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0507.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0508.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0509.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0510.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0511.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup15
