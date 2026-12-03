import Cloud.Middle.TailToMixed0512
import Cloud.Middle.TailToMixed0513
import Cloud.Middle.TailToMixed0514
import Cloud.Middle.TailToMixed0515
import Cloud.Middle.TailToMixed0516
import Cloud.Middle.TailToMixed0517
import Cloud.Middle.TailToMixed0518
import Cloud.Middle.TailToMixed0519
import Cloud.Middle.TailToMixed0520
import Cloud.Middle.TailToMixed0521
import Cloud.Middle.TailToMixed0522
import Cloud.Middle.TailToMixed0523
import Cloud.Middle.TailToMixed0524
import Cloud.Middle.TailToMixed0525
import Cloud.Middle.TailToMixed0526
import Cloud.Middle.TailToMixed0527
import Cloud.Middle.TailToMixed0528
import Cloud.Middle.TailToMixed0529
import Cloud.Middle.TailToMixed0530
import Cloud.Middle.TailToMixed0531
import Cloud.Middle.TailToMixed0532
import Cloud.Middle.TailToMixed0533
import Cloud.Middle.TailToMixed0534
import Cloud.Middle.TailToMixed0535
import Cloud.Middle.TailToMixed0536
import Cloud.Middle.TailToMixed0537
import Cloud.Middle.TailToMixed0538
import Cloud.Middle.TailToMixed0539
import Cloud.Middle.TailToMixed0540
import Cloud.Middle.TailToMixed0541
import Cloud.Middle.TailToMixed0542
import Cloud.Middle.TailToMixed0543
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup16
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 512 ≤ n) (hi : n < 544)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0512.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0513.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0514.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0515.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0516.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0517.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0518.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0519.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0520.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0521.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0522.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0523.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0524.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0525.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0526.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0527.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0528.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0529.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0530.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0531.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0532.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0533.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0534.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0535.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0536.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0537.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0538.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0539.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0540.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0541.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0542.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0543.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup16
