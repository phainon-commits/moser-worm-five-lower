import Cloud.Middle.NativeToFifth0352
import Cloud.Middle.NativeToFifth0353
import Cloud.Middle.NativeToFifth0354
import Cloud.Middle.NativeToFifth0355
import Cloud.Middle.NativeToFifth0356
import Cloud.Middle.NativeToFifth0357
import Cloud.Middle.NativeToFifth0358
import Cloud.Middle.NativeToFifth0359
import Cloud.Middle.NativeToFifth0360
import Cloud.Middle.NativeToFifth0361
import Cloud.Middle.NativeToFifth0362
import Cloud.Middle.NativeToFifth0363
import Cloud.Middle.NativeToFifth0364
import Cloud.Middle.NativeToFifth0365
import Cloud.Middle.NativeToFifth0366
import Cloud.Middle.NativeToFifth0367
import Cloud.Middle.NativeToFifth0368
import Cloud.Middle.NativeToFifth0369
import Cloud.Middle.NativeToFifth0370
import Cloud.Middle.NativeToFifth0371
import Cloud.Middle.NativeToFifth0372
import Cloud.Middle.NativeToFifth0373
import Cloud.Middle.NativeToFifth0374
import Cloud.Middle.NativeToFifth0375
import Cloud.Middle.NativeToFifth0376
import Cloud.Middle.NativeToFifth0377
import Cloud.Middle.NativeToFifth0378
import Cloud.Middle.NativeToFifth0379
import Cloud.Middle.NativeToFifth0380
import Cloud.Middle.NativeToFifth0381
import Cloud.Middle.NativeToFifth0382
import Cloud.Middle.NativeToFifth0383
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup11
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 352 ≤ n) (hi : n < 384)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0352.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0353.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0354.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0355.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0356.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0357.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0358.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0359.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0360.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0361.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0362.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0363.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0364.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0365.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0366.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0367.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0368.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0369.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0370.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0371.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0372.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0373.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0374.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0375.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0376.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0377.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0378.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0379.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0380.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0381.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0382.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0383.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup11
