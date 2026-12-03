import Cloud.Middle.TailToMixed0480
import Cloud.Middle.TailToMixed0481
import Cloud.Middle.TailToMixed0482
import Cloud.Middle.TailToMixed0483
import Cloud.Middle.TailToMixed0484
import Cloud.Middle.TailToMixed0485
import Cloud.Middle.TailToMixed0486
import Cloud.Middle.TailToMixed0487
import Cloud.Middle.TailToMixed0488
import Cloud.Middle.TailToMixed0489
import Cloud.Middle.TailToMixed0490
import Cloud.Middle.TailToMixed0491
import Cloud.Middle.TailToMixed0492
import Cloud.Middle.TailToMixed0493
import Cloud.Middle.TailToMixed0494
import Cloud.Middle.TailToMixed0495
import Cloud.Middle.TailToMixed0496
import Cloud.Middle.TailToMixed0497
import Cloud.Middle.TailToMixed0498
import Cloud.Middle.TailToMixed0499
import Cloud.Middle.TailToMixed0500
import Cloud.Middle.TailToMixed0501
import Cloud.Middle.TailToMixed0502
import Cloud.Middle.TailToMixed0503
import Cloud.Middle.TailToMixed0504
import Cloud.Middle.TailToMixed0505
import Cloud.Middle.TailToMixed0506
import Cloud.Middle.TailToMixed0507
import Cloud.Middle.TailToMixed0508
import Cloud.Middle.TailToMixed0509
import Cloud.Middle.TailToMixed0510
import Cloud.Middle.TailToMixed0511
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup15
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 480 ≤ n) (hi : n < 512)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0480.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0481.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0482.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0483.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0484.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0485.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0486.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0487.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0488.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0489.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0490.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0491.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0492.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0493.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0494.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0495.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0496.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0497.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0498.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0499.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0500.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0501.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0502.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0503.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0504.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0505.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0506.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0507.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0508.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0509.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0510.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0511.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup15
