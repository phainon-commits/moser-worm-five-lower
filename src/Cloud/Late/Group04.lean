import Cloud.Late.Part0128
import Cloud.Late.Part0129
import Cloud.Late.Part0130
import Cloud.Late.Part0131
import Cloud.Late.Part0132
import Cloud.Late.Part0133
import Cloud.Late.Part0134
import Cloud.Late.Part0135
import Cloud.Late.Part0136
import Cloud.Late.Part0137
import Cloud.Late.Part0138
import Cloud.Late.Part0139
import Cloud.Late.Part0140
import Cloud.Late.Part0141
import Cloud.Late.Part0142
import Cloud.Late.Part0143
import Cloud.Late.Part0144
import Cloud.Late.Part0145
import Cloud.Late.Part0146
import Cloud.Late.Part0147
import Cloud.Late.Part0148
import Cloud.Late.Part0149
import Cloud.Late.Part0150
import Cloud.Late.Part0151
import Cloud.Late.Part0152
import Cloud.Late.Part0153
import Cloud.Late.Part0154
import Cloud.Late.Part0155
import Cloud.Late.Part0156
import Cloud.Late.Part0157
import Cloud.Late.Part0158
import Cloud.Late.Part0159
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def Gaps04 : Prop := Part0159.Holes ∧ True
theorem group04 (stop : Gaps04) (i : Nat) (hi : i < 32) : Good (decode (32*4+i)) := by
  interval_cases i
  · exact Part0128.route (trivial)
  · exact Part0129.route (trivial)
  · exact Part0130.route (trivial)
  · exact Part0131.route (trivial)
  · exact Part0132.route (trivial)
  · exact Part0133.route (trivial)
  · exact Part0134.route (trivial)
  · exact Part0135.route (trivial)
  · exact Part0136.route (trivial)
  · exact Part0137.route (trivial)
  · exact Part0138.route (trivial)
  · exact Part0139.route (trivial)
  · exact Part0140.route (trivial)
  · exact Part0141.route (trivial)
  · exact Part0142.route (trivial)
  · exact Part0143.route (trivial)
  · exact Part0144.route (trivial)
  · exact Part0145.route (trivial)
  · exact Part0146.route (trivial)
  · exact Part0147.route (trivial)
  · exact Part0148.route (trivial)
  · exact Part0149.route (trivial)
  · exact Part0150.route (trivial)
  · exact Part0151.route (trivial)
  · exact Part0152.route (trivial)
  · exact Part0153.route (trivial)
  · exact Part0154.route (trivial)
  · exact Part0155.route (trivial)
  · exact Part0156.route (trivial)
  · exact Part0157.route (trivial)
  · exact Part0158.route (trivial)
  · exact Part0159.route (stop.1)
end FifthStrict.CloudLate
