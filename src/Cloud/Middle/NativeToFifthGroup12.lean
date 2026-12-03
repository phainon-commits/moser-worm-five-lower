import Cloud.Middle.NativeToFifth0384
import Cloud.Middle.NativeToFifth0385
import Cloud.Middle.NativeToFifth0386
import Cloud.Middle.NativeToFifth0387
import Cloud.Middle.NativeToFifth0388
import Cloud.Middle.NativeToFifth0389
import Cloud.Middle.NativeToFifth0390
import Cloud.Middle.NativeToFifth0391
import Cloud.Middle.NativeToFifth0392
import Cloud.Middle.NativeToFifth0393
import Cloud.Middle.NativeToFifth0394
import Cloud.Middle.NativeToFifth0395
import Cloud.Middle.NativeToFifth0396
import Cloud.Middle.NativeToFifth0397
import Cloud.Middle.NativeToFifth0398
import Cloud.Middle.NativeToFifth0399
import Cloud.Middle.NativeToFifth0400
import Cloud.Middle.NativeToFifth0401
import Cloud.Middle.NativeToFifth0402
import Cloud.Middle.NativeToFifth0403
import Cloud.Middle.NativeToFifth0404
import Cloud.Middle.NativeToFifth0405
import Cloud.Middle.NativeToFifth0406
import Cloud.Middle.NativeToFifth0407
import Cloud.Middle.NativeToFifth0408
import Cloud.Middle.NativeToFifth0409
import Cloud.Middle.NativeToFifth0410
import Cloud.Middle.NativeToFifth0411
import Cloud.Middle.NativeToFifth0412
import Cloud.Middle.NativeToFifth0413
import Cloud.Middle.NativeToFifth0414
import Cloud.Middle.NativeToFifth0415
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup12
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 384 ≤ n) (hi : n < 416)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0384.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0385.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0386.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0387.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0388.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0389.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0390.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0391.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0392.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0393.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0394.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0395.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0396.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0397.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0398.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0399.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0400.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0401.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0402.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0403.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0404.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0405.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0406.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0407.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0408.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0409.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0410.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0411.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0412.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0413.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0414.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0415.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup12
