import Cloud.Middle.NativeToFifth0256
import Cloud.Middle.NativeToFifth0257
import Cloud.Middle.NativeToFifth0258
import Cloud.Middle.NativeToFifth0259
import Cloud.Middle.NativeToFifth0260
import Cloud.Middle.NativeToFifth0261
import Cloud.Middle.NativeToFifth0262
import Cloud.Middle.NativeToFifth0263
import Cloud.Middle.NativeToFifth0264
import Cloud.Middle.NativeToFifth0265
import Cloud.Middle.NativeToFifth0266
import Cloud.Middle.NativeToFifth0267
import Cloud.Middle.NativeToFifth0268
import Cloud.Middle.NativeToFifth0269
import Cloud.Middle.NativeToFifth0270
import Cloud.Middle.NativeToFifth0271
import Cloud.Middle.NativeToFifth0272
import Cloud.Middle.NativeToFifth0273
import Cloud.Middle.NativeToFifth0274
import Cloud.Middle.NativeToFifth0275
import Cloud.Middle.NativeToFifth0276
import Cloud.Middle.NativeToFifth0277
import Cloud.Middle.NativeToFifth0278
import Cloud.Middle.NativeToFifth0279
import Cloud.Middle.NativeToFifth0280
import Cloud.Middle.NativeToFifth0281
import Cloud.Middle.NativeToFifth0282
import Cloud.Middle.NativeToFifth0283
import Cloud.Middle.NativeToFifth0284
import Cloud.Middle.NativeToFifth0285
import Cloud.Middle.NativeToFifth0286
import Cloud.Middle.NativeToFifth0287
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup08
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 256 ≤ n) (hi : n < 288)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0256.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0257.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0258.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0259.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0260.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0261.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0262.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0263.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0264.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0265.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0266.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0267.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0268.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0269.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0270.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0271.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0272.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0273.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0274.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0275.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0276.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0277.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0278.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0279.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0280.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0281.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0282.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0283.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0284.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0285.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0286.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0287.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup08
