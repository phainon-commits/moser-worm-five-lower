import Cloud.Middle.TailToMixed0352
import Cloud.Middle.TailToMixed0353
import Cloud.Middle.TailToMixed0354
import Cloud.Middle.TailToMixed0355
import Cloud.Middle.TailToMixed0356
import Cloud.Middle.TailToMixed0357
import Cloud.Middle.TailToMixed0358
import Cloud.Middle.TailToMixed0359
import Cloud.Middle.TailToMixed0360
import Cloud.Middle.TailToMixed0361
import Cloud.Middle.TailToMixed0362
import Cloud.Middle.TailToMixed0363
import Cloud.Middle.TailToMixed0364
import Cloud.Middle.TailToMixed0365
import Cloud.Middle.TailToMixed0366
import Cloud.Middle.TailToMixed0367
import Cloud.Middle.TailToMixed0368
import Cloud.Middle.TailToMixed0369
import Cloud.Middle.TailToMixed0370
import Cloud.Middle.TailToMixed0371
import Cloud.Middle.TailToMixed0372
import Cloud.Middle.TailToMixed0373
import Cloud.Middle.TailToMixed0374
import Cloud.Middle.TailToMixed0375
import Cloud.Middle.TailToMixed0376
import Cloud.Middle.TailToMixed0377
import Cloud.Middle.TailToMixed0378
import Cloud.Middle.TailToMixed0379
import Cloud.Middle.TailToMixed0380
import Cloud.Middle.TailToMixed0381
import Cloud.Middle.TailToMixed0382
import Cloud.Middle.TailToMixed0383
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup11
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 352 ≤ n) (hi : n < 384)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0352.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0353.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0354.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0355.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0356.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0357.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0358.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0359.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0360.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0361.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0362.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0363.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0364.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0365.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0366.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0367.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0368.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0369.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0370.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0371.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0372.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0373.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0374.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0375.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0376.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0377.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0378.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0379.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0380.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0381.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0382.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0383.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup11
