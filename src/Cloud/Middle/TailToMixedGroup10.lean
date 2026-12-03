import Cloud.Middle.TailToMixed0320
import Cloud.Middle.TailToMixed0321
import Cloud.Middle.TailToMixed0322
import Cloud.Middle.TailToMixed0323
import Cloud.Middle.TailToMixed0324
import Cloud.Middle.TailToMixed0325
import Cloud.Middle.TailToMixed0326
import Cloud.Middle.TailToMixed0327
import Cloud.Middle.TailToMixed0328
import Cloud.Middle.TailToMixed0329
import Cloud.Middle.TailToMixed0330
import Cloud.Middle.TailToMixed0331
import Cloud.Middle.TailToMixed0332
import Cloud.Middle.TailToMixed0333
import Cloud.Middle.TailToMixed0334
import Cloud.Middle.TailToMixed0335
import Cloud.Middle.TailToMixed0336
import Cloud.Middle.TailToMixed0337
import Cloud.Middle.TailToMixed0338
import Cloud.Middle.TailToMixed0339
import Cloud.Middle.TailToMixed0340
import Cloud.Middle.TailToMixed0341
import Cloud.Middle.TailToMixed0342
import Cloud.Middle.TailToMixed0343
import Cloud.Middle.TailToMixed0344
import Cloud.Middle.TailToMixed0345
import Cloud.Middle.TailToMixed0346
import Cloud.Middle.TailToMixed0347
import Cloud.Middle.TailToMixed0348
import Cloud.Middle.TailToMixed0349
import Cloud.Middle.TailToMixed0350
import Cloud.Middle.TailToMixed0351
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup10
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 320 ≤ n) (hi : n < 352)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0320.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0321.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0322.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0323.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0324.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0325.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0326.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0327.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0328.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0329.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0330.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0331.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0332.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0333.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0334.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0335.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0336.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0337.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0338.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0339.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0340.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0341.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0342.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0343.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0344.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0345.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0346.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0347.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0348.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0349.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0350.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0351.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup10
