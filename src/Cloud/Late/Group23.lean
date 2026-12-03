import Cloud.Late.Part0736
import Cloud.Late.Part0737
import Cloud.Late.Part0738
import Cloud.Late.Part0739
import Cloud.Late.Part0740
import Cloud.Late.Part0741
import Cloud.Late.Part0742
import Cloud.Late.Part0743
import Cloud.Late.Part0744
import Cloud.Late.Part0745
import Cloud.Late.Part0746
import Cloud.Late.Part0747
import Cloud.Late.Part0748
import Cloud.Late.Part0749
import Cloud.Late.Part0750
import Cloud.Late.Part0751
import Cloud.Late.Part0752
import Cloud.Late.Part0753
import Cloud.Late.Part0754
import Cloud.Late.Part0755
import Cloud.Late.Part0756
import Cloud.Late.Part0757
import Cloud.Late.Part0758
import Cloud.Late.Part0759
import Cloud.Late.Part0760
import Cloud.Late.Part0761
import Cloud.Late.Part0762
import Cloud.Late.Part0763
import Cloud.Late.Part0764
import Cloud.Late.Part0765
import Cloud.Late.Part0766
import Cloud.Late.Part0767
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def Gaps23 : Prop := Part0737.Holes ∧ True
theorem group23 (stop : Gaps23) (i : Nat) (hi : i < 32) : Good (decode (32*23+i)) := by
  interval_cases i
  · exact Part0736.route (trivial)
  · exact Part0737.route (stop.1)
  · exact Part0738.route (trivial)
  · exact Part0739.route (trivial)
  · exact Part0740.route (trivial)
  · exact Part0741.route (trivial)
  · exact Part0742.route (trivial)
  · exact Part0743.route (trivial)
  · exact Part0744.route (trivial)
  · exact Part0745.route (trivial)
  · exact Part0746.route (trivial)
  · exact Part0747.route (trivial)
  · exact Part0748.route (trivial)
  · exact Part0749.route (trivial)
  · exact Part0750.route (trivial)
  · exact Part0751.route (trivial)
  · exact Part0752.route (trivial)
  · exact Part0753.route (trivial)
  · exact Part0754.route (trivial)
  · exact Part0755.route (trivial)
  · exact Part0756.route (trivial)
  · exact Part0757.route (trivial)
  · exact Part0758.route (trivial)
  · exact Part0759.route (trivial)
  · exact Part0760.route (trivial)
  · exact Part0761.route (trivial)
  · exact Part0762.route (trivial)
  · exact Part0763.route (trivial)
  · exact Part0764.route (trivial)
  · exact Part0765.route (trivial)
  · exact Part0766.route (trivial)
  · exact Part0767.route (trivial)
end FifthStrict.CloudLate
