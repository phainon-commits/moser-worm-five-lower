import Cloud.Middle.TailToMixed0384
import Cloud.Middle.TailToMixed0385
import Cloud.Middle.TailToMixed0386
import Cloud.Middle.TailToMixed0387
import Cloud.Middle.TailToMixed0388
import Cloud.Middle.TailToMixed0389
import Cloud.Middle.TailToMixed0390
import Cloud.Middle.TailToMixed0391
import Cloud.Middle.TailToMixed0392
import Cloud.Middle.TailToMixed0393
import Cloud.Middle.TailToMixed0394
import Cloud.Middle.TailToMixed0395
import Cloud.Middle.TailToMixed0396
import Cloud.Middle.TailToMixed0397
import Cloud.Middle.TailToMixed0398
import Cloud.Middle.TailToMixed0399
import Cloud.Middle.TailToMixed0400
import Cloud.Middle.TailToMixed0401
import Cloud.Middle.TailToMixed0402
import Cloud.Middle.TailToMixed0403
import Cloud.Middle.TailToMixed0404
import Cloud.Middle.TailToMixed0405
import Cloud.Middle.TailToMixed0406
import Cloud.Middle.TailToMixed0407
import Cloud.Middle.TailToMixed0408
import Cloud.Middle.TailToMixed0409
import Cloud.Middle.TailToMixed0410
import Cloud.Middle.TailToMixed0411
import Cloud.Middle.TailToMixed0412
import Cloud.Middle.TailToMixed0413
import Cloud.Middle.TailToMixed0414
import Cloud.Middle.TailToMixed0415
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup12
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 384 ≤ n) (hi : n < 416)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0384.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0385.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0386.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0387.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0388.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0389.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0390.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0391.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0392.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0393.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0394.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0395.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0396.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0397.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0398.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0399.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0400.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0401.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0402.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0403.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0404.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0405.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0406.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0407.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0408.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0409.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0410.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0411.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0412.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0413.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0414.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0415.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup12
