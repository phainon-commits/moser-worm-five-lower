import Cloud.Late.Part0320
import Cloud.Late.Part0321
import Cloud.Late.Part0322
import Cloud.Late.Part0323
import Cloud.Late.Part0324
import Cloud.Late.Part0325
import Cloud.Late.Part0326
import Cloud.Late.Part0327
import Cloud.Late.Part0328
import Cloud.Late.Part0329
import Cloud.Late.Part0330
import Cloud.Late.Part0331
import Cloud.Late.Part0332
import Cloud.Late.Part0333
import Cloud.Late.Part0334
import Cloud.Late.Part0335
import Cloud.Late.Part0336
import Cloud.Late.Part0337
import Cloud.Late.Part0338
import Cloud.Late.Part0339
import Cloud.Late.Part0340
import Cloud.Late.Part0341
import Cloud.Late.Part0342
import Cloud.Late.Part0343
import Cloud.Late.Part0344
import Cloud.Late.Part0345
import Cloud.Late.Part0346
import Cloud.Late.Part0347
import Cloud.Late.Part0348
import Cloud.Late.Part0349
import Cloud.Late.Part0350
import Cloud.Late.Part0351
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def Gaps10 : Prop := Part0321.Holes ∧ Part0337.Holes ∧ True
theorem group10 (stop : Gaps10) (i : Nat) (hi : i < 32) : Good (decode (32*10+i)) := by
  interval_cases i
  · exact Part0320.route (trivial)
  · exact Part0321.route (stop.1)
  · exact Part0322.route (trivial)
  · exact Part0323.route (trivial)
  · exact Part0324.route (trivial)
  · exact Part0325.route (trivial)
  · exact Part0326.route (trivial)
  · exact Part0327.route (trivial)
  · exact Part0328.route (trivial)
  · exact Part0329.route (trivial)
  · exact Part0330.route (trivial)
  · exact Part0331.route (trivial)
  · exact Part0332.route (trivial)
  · exact Part0333.route (trivial)
  · exact Part0334.route (trivial)
  · exact Part0335.route (trivial)
  · exact Part0336.route (trivial)
  · exact Part0337.route (stop.2.1)
  · exact Part0338.route (trivial)
  · exact Part0339.route (trivial)
  · exact Part0340.route (trivial)
  · exact Part0341.route (trivial)
  · exact Part0342.route (trivial)
  · exact Part0343.route (trivial)
  · exact Part0344.route (trivial)
  · exact Part0345.route (trivial)
  · exact Part0346.route (trivial)
  · exact Part0347.route (trivial)
  · exact Part0348.route (trivial)
  · exact Part0349.route (trivial)
  · exact Part0350.route (trivial)
  · exact Part0351.route (trivial)
end FifthStrict.CloudLate
