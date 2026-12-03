import Cloud.Late.Part0896
import Cloud.Late.Part0897
import Cloud.Late.Part0898
import Cloud.Late.Part0899
import Cloud.Late.Part0900
import Cloud.Late.Part0901
import Cloud.Late.Part0902
import Cloud.Late.Part0903
import Cloud.Late.Part0904
import Cloud.Late.Part0905
import Cloud.Late.Part0906
import Cloud.Late.Part0907
import Cloud.Late.Part0908
import Cloud.Late.Part0909
import Cloud.Late.Part0910
import Cloud.Late.Part0911
import Cloud.Late.Part0912
import Cloud.Late.Part0913
import Cloud.Late.Part0914
import Cloud.Late.Part0915
import Cloud.Late.Part0916
import Cloud.Late.Part0917
import Cloud.Late.Part0918
import Cloud.Late.Part0919
import Cloud.Late.Part0920
import Cloud.Late.Part0921
import Cloud.Late.Part0922
import Cloud.Late.Part0923
import Cloud.Late.Part0924
import Cloud.Late.Part0925
import Cloud.Late.Part0926
import Cloud.Late.Part0927
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def Gaps28 : Prop := Part0927.Holes ∧ True
theorem group28 (stop : Gaps28) (i : Nat) (hi : i < 32) : Good (decode (32*28+i)) := by
  interval_cases i
  · exact Part0896.route (trivial)
  · exact Part0897.route (trivial)
  · exact Part0898.route (trivial)
  · exact Part0899.route (trivial)
  · exact Part0900.route (trivial)
  · exact Part0901.route (trivial)
  · exact Part0902.route (trivial)
  · exact Part0903.route (trivial)
  · exact Part0904.route (trivial)
  · exact Part0905.route (trivial)
  · exact Part0906.route (trivial)
  · exact Part0907.route (trivial)
  · exact Part0908.route (trivial)
  · exact Part0909.route (trivial)
  · exact Part0910.route (trivial)
  · exact Part0911.route (trivial)
  · exact Part0912.route (trivial)
  · exact Part0913.route (trivial)
  · exact Part0914.route (trivial)
  · exact Part0915.route (trivial)
  · exact Part0916.route (trivial)
  · exact Part0917.route (trivial)
  · exact Part0918.route (trivial)
  · exact Part0919.route (trivial)
  · exact Part0920.route (trivial)
  · exact Part0921.route (trivial)
  · exact Part0922.route (trivial)
  · exact Part0923.route (trivial)
  · exact Part0924.route (trivial)
  · exact Part0925.route (trivial)
  · exact Part0926.route (trivial)
  · exact Part0927.route (stop.1)
end FifthStrict.CloudLate
