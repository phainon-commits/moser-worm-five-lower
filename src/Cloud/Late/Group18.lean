import Cloud.Late.Part0576
import Cloud.Late.Part0577
import Cloud.Late.Part0578
import Cloud.Late.Part0579
import Cloud.Late.Part0580
import Cloud.Late.Part0581
import Cloud.Late.Part0582
import Cloud.Late.Part0583
import Cloud.Late.Part0584
import Cloud.Late.Part0585
import Cloud.Late.Part0586
import Cloud.Late.Part0587
import Cloud.Late.Part0588
import Cloud.Late.Part0589
import Cloud.Late.Part0590
import Cloud.Late.Part0591
import Cloud.Late.Part0592
import Cloud.Late.Part0593
import Cloud.Late.Part0594
import Cloud.Late.Part0595
import Cloud.Late.Part0596
import Cloud.Late.Part0597
import Cloud.Late.Part0598
import Cloud.Late.Part0599
import Cloud.Late.Part0600
import Cloud.Late.Part0601
import Cloud.Late.Part0602
import Cloud.Late.Part0603
import Cloud.Late.Part0604
import Cloud.Late.Part0605
import Cloud.Late.Part0606
import Cloud.Late.Part0607
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def Gaps18 : Prop := Part0593.Holes ∧ True
theorem group18 (stop : Gaps18) (i : Nat) (hi : i < 32) : Good (decode (32*18+i)) := by
  interval_cases i
  · exact Part0576.route (trivial)
  · exact Part0577.route (trivial)
  · exact Part0578.route (trivial)
  · exact Part0579.route (trivial)
  · exact Part0580.route (trivial)
  · exact Part0581.route (trivial)
  · exact Part0582.route (trivial)
  · exact Part0583.route (trivial)
  · exact Part0584.route (trivial)
  · exact Part0585.route (trivial)
  · exact Part0586.route (trivial)
  · exact Part0587.route (trivial)
  · exact Part0588.route (trivial)
  · exact Part0589.route (trivial)
  · exact Part0590.route (trivial)
  · exact Part0591.route (trivial)
  · exact Part0592.route (trivial)
  · exact Part0593.route (stop.1)
  · exact Part0594.route (trivial)
  · exact Part0595.route (trivial)
  · exact Part0596.route (trivial)
  · exact Part0597.route (trivial)
  · exact Part0598.route (trivial)
  · exact Part0599.route (trivial)
  · exact Part0600.route (trivial)
  · exact Part0601.route (trivial)
  · exact Part0602.route (trivial)
  · exact Part0603.route (trivial)
  · exact Part0604.route (trivial)
  · exact Part0605.route (trivial)
  · exact Part0606.route (trivial)
  · exact Part0607.route (trivial)
end FifthStrict.CloudLate
