import Cloud.Late.Part0256
import Cloud.Late.Part0257
import Cloud.Late.Part0258
import Cloud.Late.Part0259
import Cloud.Late.Part0260
import Cloud.Late.Part0261
import Cloud.Late.Part0262
import Cloud.Late.Part0263
import Cloud.Late.Part0264
import Cloud.Late.Part0265
import Cloud.Late.Part0266
import Cloud.Late.Part0267
import Cloud.Late.Part0268
import Cloud.Late.Part0269
import Cloud.Late.Part0270
import Cloud.Late.Part0271
import Cloud.Late.Part0272
import Cloud.Late.Part0273
import Cloud.Late.Part0274
import Cloud.Late.Part0275
import Cloud.Late.Part0276
import Cloud.Late.Part0277
import Cloud.Late.Part0278
import Cloud.Late.Part0279
import Cloud.Late.Part0280
import Cloud.Late.Part0281
import Cloud.Late.Part0282
import Cloud.Late.Part0283
import Cloud.Late.Part0284
import Cloud.Late.Part0285
import Cloud.Late.Part0286
import Cloud.Late.Part0287
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def Gaps08 : Prop := Part0270.Holes ∧ True
theorem group08 (stop : Gaps08) (i : Nat) (hi : i < 32) : Good (decode (32*8+i)) := by
  interval_cases i
  · exact Part0256.route (trivial)
  · exact Part0257.route (trivial)
  · exact Part0258.route (trivial)
  · exact Part0259.route (trivial)
  · exact Part0260.route (trivial)
  · exact Part0261.route (trivial)
  · exact Part0262.route (trivial)
  · exact Part0263.route (trivial)
  · exact Part0264.route (trivial)
  · exact Part0265.route (trivial)
  · exact Part0266.route (trivial)
  · exact Part0267.route (trivial)
  · exact Part0268.route (trivial)
  · exact Part0269.route (trivial)
  · exact Part0270.route (stop.1)
  · exact Part0271.route (trivial)
  · exact Part0272.route (trivial)
  · exact Part0273.route (trivial)
  · exact Part0274.route (trivial)
  · exact Part0275.route (trivial)
  · exact Part0276.route (trivial)
  · exact Part0277.route (trivial)
  · exact Part0278.route (trivial)
  · exact Part0279.route (trivial)
  · exact Part0280.route (trivial)
  · exact Part0281.route (trivial)
  · exact Part0282.route (trivial)
  · exact Part0283.route (trivial)
  · exact Part0284.route (trivial)
  · exact Part0285.route (trivial)
  · exact Part0286.route (trivial)
  · exact Part0287.route (trivial)
end FifthStrict.CloudLate
