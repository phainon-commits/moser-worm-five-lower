import Cloud.Late.Part0768
import Cloud.Late.Part0769
import Cloud.Late.Part0770
import Cloud.Late.Part0771
import Cloud.Late.Part0772
import Cloud.Late.Part0773
import Cloud.Late.Part0774
import Cloud.Late.Part0775
import Cloud.Late.Part0776
import Cloud.Late.Part0777
import Cloud.Late.Part0778
import Cloud.Late.Part0779
import Cloud.Late.Part0780
import Cloud.Late.Part0781
import Cloud.Late.Part0782
import Cloud.Late.Part0783
import Cloud.Late.Part0784
import Cloud.Late.Part0785
import Cloud.Late.Part0786
import Cloud.Late.Part0787
import Cloud.Late.Part0788
import Cloud.Late.Part0789
import Cloud.Late.Part0790
import Cloud.Late.Part0791
import Cloud.Late.Part0792
import Cloud.Late.Part0793
import Cloud.Late.Part0794
import Cloud.Late.Part0795
import Cloud.Late.Part0796
import Cloud.Late.Part0797
import Cloud.Late.Part0798
import Cloud.Late.Part0799
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def Gaps24 : Prop := Part0768.Holes ∧ Part0783.Holes ∧ True
theorem group24 (stop : Gaps24) (i : Nat) (hi : i < 32) : Good (decode (32*24+i)) := by
  interval_cases i
  · exact Part0768.route (stop.1)
  · exact Part0769.route (trivial)
  · exact Part0770.route (trivial)
  · exact Part0771.route (trivial)
  · exact Part0772.route (trivial)
  · exact Part0773.route (trivial)
  · exact Part0774.route (trivial)
  · exact Part0775.route (trivial)
  · exact Part0776.route (trivial)
  · exact Part0777.route (trivial)
  · exact Part0778.route (trivial)
  · exact Part0779.route (trivial)
  · exact Part0780.route (trivial)
  · exact Part0781.route (trivial)
  · exact Part0782.route (trivial)
  · exact Part0783.route (stop.2.1)
  · exact Part0784.route (trivial)
  · exact Part0785.route (trivial)
  · exact Part0786.route (trivial)
  · exact Part0787.route (trivial)
  · exact Part0788.route (trivial)
  · exact Part0789.route (trivial)
  · exact Part0790.route (trivial)
  · exact Part0791.route (trivial)
  · exact Part0792.route (trivial)
  · exact Part0793.route (trivial)
  · exact Part0794.route (trivial)
  · exact Part0795.route (trivial)
  · exact Part0796.route (trivial)
  · exact Part0797.route (trivial)
  · exact Part0798.route (trivial)
  · exact Part0799.route (trivial)
end FifthStrict.CloudLate
