import Cloud.Late.Part0096
import Cloud.Late.Part0097
import Cloud.Late.Part0098
import Cloud.Late.Part0099
import Cloud.Late.Part0100
import Cloud.Late.Part0101
import Cloud.Late.Part0102
import Cloud.Late.Part0103
import Cloud.Late.Part0104
import Cloud.Late.Part0105
import Cloud.Late.Part0106
import Cloud.Late.Part0107
import Cloud.Late.Part0108
import Cloud.Late.Part0109
import Cloud.Late.Part0110
import Cloud.Late.Part0111
import Cloud.Late.Part0112
import Cloud.Late.Part0113
import Cloud.Late.Part0114
import Cloud.Late.Part0115
import Cloud.Late.Part0116
import Cloud.Late.Part0117
import Cloud.Late.Part0118
import Cloud.Late.Part0119
import Cloud.Late.Part0120
import Cloud.Late.Part0121
import Cloud.Late.Part0122
import Cloud.Late.Part0123
import Cloud.Late.Part0124
import Cloud.Late.Part0125
import Cloud.Late.Part0126
import Cloud.Late.Part0127
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def Gaps03 : Prop := Part0113.Holes ∧ True
theorem group03 (stop : Gaps03) (i : Nat) (hi : i < 32) : Good (decode (32*3+i)) := by
  interval_cases i
  · exact Part0096.route (trivial)
  · exact Part0097.route (trivial)
  · exact Part0098.route (trivial)
  · exact Part0099.route (trivial)
  · exact Part0100.route (trivial)
  · exact Part0101.route (trivial)
  · exact Part0102.route (trivial)
  · exact Part0103.route (trivial)
  · exact Part0104.route (trivial)
  · exact Part0105.route (trivial)
  · exact Part0106.route (trivial)
  · exact Part0107.route (trivial)
  · exact Part0108.route (trivial)
  · exact Part0109.route (trivial)
  · exact Part0110.route (trivial)
  · exact Part0111.route (trivial)
  · exact Part0112.route (trivial)
  · exact Part0113.route (stop.1)
  · exact Part0114.route (trivial)
  · exact Part0115.route (trivial)
  · exact Part0116.route (trivial)
  · exact Part0117.route (trivial)
  · exact Part0118.route (trivial)
  · exact Part0119.route (trivial)
  · exact Part0120.route (trivial)
  · exact Part0121.route (trivial)
  · exact Part0122.route (trivial)
  · exact Part0123.route (trivial)
  · exact Part0124.route (trivial)
  · exact Part0125.route (trivial)
  · exact Part0126.route (trivial)
  · exact Part0127.route (trivial)
end FifthStrict.CloudLate
