import Cloud.Late.Part0608
import Cloud.Late.Part0609
import Cloud.Late.Part0610
import Cloud.Late.Part0611
import Cloud.Late.Part0612
import Cloud.Late.Part0613
import Cloud.Late.Part0614
import Cloud.Late.Part0615
import Cloud.Late.Part0616
import Cloud.Late.Part0617
import Cloud.Late.Part0618
import Cloud.Late.Part0619
import Cloud.Late.Part0620
import Cloud.Late.Part0621
import Cloud.Late.Part0622
import Cloud.Late.Part0623
import Cloud.Late.Part0624
import Cloud.Late.Part0625
import Cloud.Late.Part0626
import Cloud.Late.Part0627
import Cloud.Late.Part0628
import Cloud.Late.Part0629
import Cloud.Late.Part0630
import Cloud.Late.Part0631
import Cloud.Late.Part0632
import Cloud.Late.Part0633
import Cloud.Late.Part0634
import Cloud.Late.Part0635
import Cloud.Late.Part0636
import Cloud.Late.Part0637
import Cloud.Late.Part0638
import Cloud.Late.Part0639
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def Gaps19 : Prop := Part0609.Holes ∧ True
theorem group19 (stop : Gaps19) (i : Nat) (hi : i < 32) : Good (decode (32*19+i)) := by
  interval_cases i
  · exact Part0608.route (trivial)
  · exact Part0609.route (stop.1)
  · exact Part0610.route (trivial)
  · exact Part0611.route (trivial)
  · exact Part0612.route (trivial)
  · exact Part0613.route (trivial)
  · exact Part0614.route (trivial)
  · exact Part0615.route (trivial)
  · exact Part0616.route (trivial)
  · exact Part0617.route (trivial)
  · exact Part0618.route (trivial)
  · exact Part0619.route (trivial)
  · exact Part0620.route (trivial)
  · exact Part0621.route (trivial)
  · exact Part0622.route (trivial)
  · exact Part0623.route (trivial)
  · exact Part0624.route (trivial)
  · exact Part0625.route (trivial)
  · exact Part0626.route (trivial)
  · exact Part0627.route (trivial)
  · exact Part0628.route (trivial)
  · exact Part0629.route (trivial)
  · exact Part0630.route (trivial)
  · exact Part0631.route (trivial)
  · exact Part0632.route (trivial)
  · exact Part0633.route (trivial)
  · exact Part0634.route (trivial)
  · exact Part0635.route (trivial)
  · exact Part0636.route (trivial)
  · exact Part0637.route (trivial)
  · exact Part0638.route (trivial)
  · exact Part0639.route (trivial)
end FifthStrict.CloudLate
