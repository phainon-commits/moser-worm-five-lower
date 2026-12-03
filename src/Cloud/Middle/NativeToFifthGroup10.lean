import Cloud.Middle.NativeToFifth0320
import Cloud.Middle.NativeToFifth0321
import Cloud.Middle.NativeToFifth0322
import Cloud.Middle.NativeToFifth0323
import Cloud.Middle.NativeToFifth0324
import Cloud.Middle.NativeToFifth0325
import Cloud.Middle.NativeToFifth0326
import Cloud.Middle.NativeToFifth0327
import Cloud.Middle.NativeToFifth0328
import Cloud.Middle.NativeToFifth0329
import Cloud.Middle.NativeToFifth0330
import Cloud.Middle.NativeToFifth0331
import Cloud.Middle.NativeToFifth0332
import Cloud.Middle.NativeToFifth0333
import Cloud.Middle.NativeToFifth0334
import Cloud.Middle.NativeToFifth0335
import Cloud.Middle.NativeToFifth0336
import Cloud.Middle.NativeToFifth0337
import Cloud.Middle.NativeToFifth0338
import Cloud.Middle.NativeToFifth0339
import Cloud.Middle.NativeToFifth0340
import Cloud.Middle.NativeToFifth0341
import Cloud.Middle.NativeToFifth0342
import Cloud.Middle.NativeToFifth0343
import Cloud.Middle.NativeToFifth0344
import Cloud.Middle.NativeToFifth0345
import Cloud.Middle.NativeToFifth0346
import Cloud.Middle.NativeToFifth0347
import Cloud.Middle.NativeToFifth0348
import Cloud.Middle.NativeToFifth0349
import Cloud.Middle.NativeToFifth0350
import Cloud.Middle.NativeToFifth0351
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup10
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 320 ≤ n) (hi : n < 352)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0320.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0321.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0322.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0323.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0324.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0325.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0326.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0327.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0328.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0329.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0330.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0331.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0332.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0333.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0334.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0335.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0336.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0337.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0338.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0339.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0340.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0341.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0342.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0343.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0344.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0345.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0346.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0347.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0348.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0349.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0350.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0351.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup10
