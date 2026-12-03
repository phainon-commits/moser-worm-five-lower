import Cloud.Middle.TailToMixed0256
import Cloud.Middle.TailToMixed0257
import Cloud.Middle.TailToMixed0258
import Cloud.Middle.TailToMixed0259
import Cloud.Middle.TailToMixed0260
import Cloud.Middle.TailToMixed0261
import Cloud.Middle.TailToMixed0262
import Cloud.Middle.TailToMixed0263
import Cloud.Middle.TailToMixed0264
import Cloud.Middle.TailToMixed0265
import Cloud.Middle.TailToMixed0266
import Cloud.Middle.TailToMixed0267
import Cloud.Middle.TailToMixed0268
import Cloud.Middle.TailToMixed0269
import Cloud.Middle.TailToMixed0270
import Cloud.Middle.TailToMixed0271
import Cloud.Middle.TailToMixed0272
import Cloud.Middle.TailToMixed0273
import Cloud.Middle.TailToMixed0274
import Cloud.Middle.TailToMixed0275
import Cloud.Middle.TailToMixed0276
import Cloud.Middle.TailToMixed0277
import Cloud.Middle.TailToMixed0278
import Cloud.Middle.TailToMixed0279
import Cloud.Middle.TailToMixed0280
import Cloud.Middle.TailToMixed0281
import Cloud.Middle.TailToMixed0282
import Cloud.Middle.TailToMixed0283
import Cloud.Middle.TailToMixed0284
import Cloud.Middle.TailToMixed0285
import Cloud.Middle.TailToMixed0286
import Cloud.Middle.TailToMixed0287
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup08
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 256 ≤ n) (hi : n < 288)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0256.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0257.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0258.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0259.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0260.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0261.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0262.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0263.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0264.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0265.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0266.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0267.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0268.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0269.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0270.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0271.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0272.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0273.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0274.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0275.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0276.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0277.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0278.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0279.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0280.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0281.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0282.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0283.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0284.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0285.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0286.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0287.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup08
