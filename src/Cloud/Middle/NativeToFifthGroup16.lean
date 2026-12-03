import Cloud.Middle.NativeToFifth0512
import Cloud.Middle.NativeToFifth0513
import Cloud.Middle.NativeToFifth0514
import Cloud.Middle.NativeToFifth0515
import Cloud.Middle.NativeToFifth0516
import Cloud.Middle.NativeToFifth0517
import Cloud.Middle.NativeToFifth0518
import Cloud.Middle.NativeToFifth0519
import Cloud.Middle.NativeToFifth0520
import Cloud.Middle.NativeToFifth0521
import Cloud.Middle.NativeToFifth0522
import Cloud.Middle.NativeToFifth0523
import Cloud.Middle.NativeToFifth0524
import Cloud.Middle.NativeToFifth0525
import Cloud.Middle.NativeToFifth0526
import Cloud.Middle.NativeToFifth0527
import Cloud.Middle.NativeToFifth0528
import Cloud.Middle.NativeToFifth0529
import Cloud.Middle.NativeToFifth0530
import Cloud.Middle.NativeToFifth0531
import Cloud.Middle.NativeToFifth0532
import Cloud.Middle.NativeToFifth0533
import Cloud.Middle.NativeToFifth0534
import Cloud.Middle.NativeToFifth0535
import Cloud.Middle.NativeToFifth0536
import Cloud.Middle.NativeToFifth0537
import Cloud.Middle.NativeToFifth0538
import Cloud.Middle.NativeToFifth0539
import Cloud.Middle.NativeToFifth0540
import Cloud.Middle.NativeToFifth0541
import Cloud.Middle.NativeToFifth0542
import Cloud.Middle.NativeToFifth0543
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup16
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 512 ≤ n) (hi : n < 544)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0512.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0513.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0514.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0515.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0516.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0517.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0518.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0519.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0520.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0521.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0522.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0523.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0524.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0525.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0526.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0527.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0528.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0529.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0530.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0531.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0532.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0533.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0534.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0535.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0536.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0537.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0538.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0539.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0540.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0541.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0542.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0543.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup16
