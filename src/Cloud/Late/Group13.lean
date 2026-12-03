import Cloud.Late.Part0416
import Cloud.Late.Part0417
import Cloud.Late.Part0418
import Cloud.Late.Part0419
import Cloud.Late.Part0420
import Cloud.Late.Part0421
import Cloud.Late.Part0422
import Cloud.Late.Part0423
import Cloud.Late.Part0424
import Cloud.Late.Part0425
import Cloud.Late.Part0426
import Cloud.Late.Part0427
import Cloud.Late.Part0428
import Cloud.Late.Part0429
import Cloud.Late.Part0430
import Cloud.Late.Part0431
import Cloud.Late.Part0432
import Cloud.Late.Part0433
import Cloud.Late.Part0434
import Cloud.Late.Part0435
import Cloud.Late.Part0436
import Cloud.Late.Part0437
import Cloud.Late.Part0438
import Cloud.Late.Part0439
import Cloud.Late.Part0440
import Cloud.Late.Part0441
import Cloud.Late.Part0442
import Cloud.Late.Part0443
import Cloud.Late.Part0444
import Cloud.Late.Part0445
import Cloud.Late.Part0446
import Cloud.Late.Part0447
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def Gaps13 : Prop := True
theorem group13 (stop : Gaps13) (i : Nat) (hi : i < 32) : Good (decode (32*13+i)) := by
  interval_cases i
  · exact Part0416.route (trivial)
  · exact Part0417.route (trivial)
  · exact Part0418.route (trivial)
  · exact Part0419.route (trivial)
  · exact Part0420.route (trivial)
  · exact Part0421.route (trivial)
  · exact Part0422.route (trivial)
  · exact Part0423.route (trivial)
  · exact Part0424.route (trivial)
  · exact Part0425.route (trivial)
  · exact Part0426.route (trivial)
  · exact Part0427.route (trivial)
  · exact Part0428.route (trivial)
  · exact Part0429.route (trivial)
  · exact Part0430.route (trivial)
  · exact Part0431.route (trivial)
  · exact Part0432.route (trivial)
  · exact Part0433.route (trivial)
  · exact Part0434.route (trivial)
  · exact Part0435.route (trivial)
  · exact Part0436.route (trivial)
  · exact Part0437.route (trivial)
  · exact Part0438.route (trivial)
  · exact Part0439.route (trivial)
  · exact Part0440.route (trivial)
  · exact Part0441.route (trivial)
  · exact Part0442.route (trivial)
  · exact Part0443.route (trivial)
  · exact Part0444.route (trivial)
  · exact Part0445.route (trivial)
  · exact Part0446.route (trivial)
  · exact Part0447.route (trivial)
end FifthStrict.CloudLate
