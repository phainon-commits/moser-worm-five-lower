import Cloud.Late.Part0832
import Cloud.Late.Part0833
import Cloud.Late.Part0834
import Cloud.Late.Part0835
import Cloud.Late.Part0836
import Cloud.Late.Part0837
import Cloud.Late.Part0838
import Cloud.Late.Part0839
import Cloud.Late.Part0840
import Cloud.Late.Part0841
import Cloud.Late.Part0842
import Cloud.Late.Part0843
import Cloud.Late.Part0844
import Cloud.Late.Part0845
import Cloud.Late.Part0846
import Cloud.Late.Part0847
import Cloud.Late.Part0848
import Cloud.Late.Part0849
import Cloud.Late.Part0850
import Cloud.Late.Part0851
import Cloud.Late.Part0852
import Cloud.Late.Part0853
import Cloud.Late.Part0854
import Cloud.Late.Part0855
import Cloud.Late.Part0856
import Cloud.Late.Part0857
import Cloud.Late.Part0858
import Cloud.Late.Part0859
import Cloud.Late.Part0860
import Cloud.Late.Part0861
import Cloud.Late.Part0862
import Cloud.Late.Part0863
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def Gaps26 : Prop := True
theorem group26 (stop : Gaps26) (i : Nat) (hi : i < 32) : Good (decode (32*26+i)) := by
  interval_cases i
  · exact Part0832.route (trivial)
  · exact Part0833.route (trivial)
  · exact Part0834.route (trivial)
  · exact Part0835.route (trivial)
  · exact Part0836.route (trivial)
  · exact Part0837.route (trivial)
  · exact Part0838.route (trivial)
  · exact Part0839.route (trivial)
  · exact Part0840.route (trivial)
  · exact Part0841.route (trivial)
  · exact Part0842.route (trivial)
  · exact Part0843.route (trivial)
  · exact Part0844.route (trivial)
  · exact Part0845.route (trivial)
  · exact Part0846.route (trivial)
  · exact Part0847.route (trivial)
  · exact Part0848.route (trivial)
  · exact Part0849.route (trivial)
  · exact Part0850.route (trivial)
  · exact Part0851.route (trivial)
  · exact Part0852.route (trivial)
  · exact Part0853.route (trivial)
  · exact Part0854.route (trivial)
  · exact Part0855.route (trivial)
  · exact Part0856.route (trivial)
  · exact Part0857.route (trivial)
  · exact Part0858.route (trivial)
  · exact Part0859.route (trivial)
  · exact Part0860.route (trivial)
  · exact Part0861.route (trivial)
  · exact Part0862.route (trivial)
  · exact Part0863.route (trivial)
end FifthStrict.CloudLate
