import Cloud.Middle.NativeToFifth0480
import Cloud.Middle.NativeToFifth0481
import Cloud.Middle.NativeToFifth0482
import Cloud.Middle.NativeToFifth0483
import Cloud.Middle.NativeToFifth0484
import Cloud.Middle.NativeToFifth0485
import Cloud.Middle.NativeToFifth0486
import Cloud.Middle.NativeToFifth0487
import Cloud.Middle.NativeToFifth0488
import Cloud.Middle.NativeToFifth0489
import Cloud.Middle.NativeToFifth0490
import Cloud.Middle.NativeToFifth0491
import Cloud.Middle.NativeToFifth0492
import Cloud.Middle.NativeToFifth0493
import Cloud.Middle.NativeToFifth0494
import Cloud.Middle.NativeToFifth0495
import Cloud.Middle.NativeToFifth0496
import Cloud.Middle.NativeToFifth0497
import Cloud.Middle.NativeToFifth0498
import Cloud.Middle.NativeToFifth0499
import Cloud.Middle.NativeToFifth0500
import Cloud.Middle.NativeToFifth0501
import Cloud.Middle.NativeToFifth0502
import Cloud.Middle.NativeToFifth0503
import Cloud.Middle.NativeToFifth0504
import Cloud.Middle.NativeToFifth0505
import Cloud.Middle.NativeToFifth0506
import Cloud.Middle.NativeToFifth0507
import Cloud.Middle.NativeToFifth0508
import Cloud.Middle.NativeToFifth0509
import Cloud.Middle.NativeToFifth0510
import Cloud.Middle.NativeToFifth0511
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup15
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 480 ≤ n) (hi : n < 512)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0480.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0481.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0482.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0483.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0484.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0485.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0486.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0487.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0488.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0489.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0490.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0491.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0492.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0493.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0494.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0495.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0496.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0497.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0498.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0499.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0500.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0501.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0502.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0503.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0504.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0505.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0506.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0507.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0508.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0509.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0510.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0511.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup15
