import Cloud.Late.Part0224
import Cloud.Late.Part0225
import Cloud.Late.Part0226
import Cloud.Late.Part0227
import Cloud.Late.Part0228
import Cloud.Late.Part0229
import Cloud.Late.Part0230
import Cloud.Late.Part0231
import Cloud.Late.Part0232
import Cloud.Late.Part0233
import Cloud.Late.Part0234
import Cloud.Late.Part0235
import Cloud.Late.Part0236
import Cloud.Late.Part0237
import Cloud.Late.Part0238
import Cloud.Late.Part0239
import Cloud.Late.Part0240
import Cloud.Late.Part0241
import Cloud.Late.Part0242
import Cloud.Late.Part0243
import Cloud.Late.Part0244
import Cloud.Late.Part0245
import Cloud.Late.Part0246
import Cloud.Late.Part0247
import Cloud.Late.Part0248
import Cloud.Late.Part0249
import Cloud.Late.Part0250
import Cloud.Late.Part0251
import Cloud.Late.Part0252
import Cloud.Late.Part0253
import Cloud.Late.Part0254
import Cloud.Late.Part0255
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def Gaps07 : Prop := Part0225.Holes ∧ True
theorem group07 (stop : Gaps07) (i : Nat) (hi : i < 32) : Good (decode (32*7+i)) := by
  interval_cases i
  · exact Part0224.route (trivial)
  · exact Part0225.route (stop.1)
  · exact Part0226.route (trivial)
  · exact Part0227.route (trivial)
  · exact Part0228.route (trivial)
  · exact Part0229.route (trivial)
  · exact Part0230.route (trivial)
  · exact Part0231.route (trivial)
  · exact Part0232.route (trivial)
  · exact Part0233.route (trivial)
  · exact Part0234.route (trivial)
  · exact Part0235.route (trivial)
  · exact Part0236.route (trivial)
  · exact Part0237.route (trivial)
  · exact Part0238.route (trivial)
  · exact Part0239.route (trivial)
  · exact Part0240.route (trivial)
  · exact Part0241.route (trivial)
  · exact Part0242.route (trivial)
  · exact Part0243.route (trivial)
  · exact Part0244.route (trivial)
  · exact Part0245.route (trivial)
  · exact Part0246.route (trivial)
  · exact Part0247.route (trivial)
  · exact Part0248.route (trivial)
  · exact Part0249.route (trivial)
  · exact Part0250.route (trivial)
  · exact Part0251.route (trivial)
  · exact Part0252.route (trivial)
  · exact Part0253.route (trivial)
  · exact Part0254.route (trivial)
  · exact Part0255.route (trivial)
end FifthStrict.CloudLate
