import Cloud.Late.Part0480
import Cloud.Late.Part0481
import Cloud.Late.Part0482
import Cloud.Late.Part0483
import Cloud.Late.Part0484
import Cloud.Late.Part0485
import Cloud.Late.Part0486
import Cloud.Late.Part0487
import Cloud.Late.Part0488
import Cloud.Late.Part0489
import Cloud.Late.Part0490
import Cloud.Late.Part0491
import Cloud.Late.Part0492
import Cloud.Late.Part0493
import Cloud.Late.Part0494
import Cloud.Late.Part0495
import Cloud.Late.Part0496
import Cloud.Late.Part0497
import Cloud.Late.Part0498
import Cloud.Late.Part0499
import Cloud.Late.Part0500
import Cloud.Late.Part0501
import Cloud.Late.Part0502
import Cloud.Late.Part0503
import Cloud.Late.Part0504
import Cloud.Late.Part0505
import Cloud.Late.Part0506
import Cloud.Late.Part0507
import Cloud.Late.Part0508
import Cloud.Late.Part0509
import Cloud.Late.Part0510
import Cloud.Late.Part0511
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def Gaps15 : Prop := Part0481.Holes ∧ Part0508.Holes ∧ True
theorem group15 (stop : Gaps15) (i : Nat) (hi : i < 32) : Good (decode (32*15+i)) := by
  interval_cases i
  · exact Part0480.route (trivial)
  · exact Part0481.route (stop.1)
  · exact Part0482.route (trivial)
  · exact Part0483.route (trivial)
  · exact Part0484.route (trivial)
  · exact Part0485.route (trivial)
  · exact Part0486.route (trivial)
  · exact Part0487.route (trivial)
  · exact Part0488.route (trivial)
  · exact Part0489.route (trivial)
  · exact Part0490.route (trivial)
  · exact Part0491.route (trivial)
  · exact Part0492.route (trivial)
  · exact Part0493.route (trivial)
  · exact Part0494.route (trivial)
  · exact Part0495.route (trivial)
  · exact Part0496.route (trivial)
  · exact Part0497.route (trivial)
  · exact Part0498.route (trivial)
  · exact Part0499.route (trivial)
  · exact Part0500.route (trivial)
  · exact Part0501.route (trivial)
  · exact Part0502.route (trivial)
  · exact Part0503.route (trivial)
  · exact Part0504.route (trivial)
  · exact Part0505.route (trivial)
  · exact Part0506.route (trivial)
  · exact Part0507.route (trivial)
  · exact Part0508.route (stop.2.1)
  · exact Part0509.route (trivial)
  · exact Part0510.route (trivial)
  · exact Part0511.route (trivial)
end FifthStrict.CloudLate
