import Cloud.Late.Part0160
import Cloud.Late.Part0161
import Cloud.Late.Part0162
import Cloud.Late.Part0163
import Cloud.Late.Part0164
import Cloud.Late.Part0165
import Cloud.Late.Part0166
import Cloud.Late.Part0167
import Cloud.Late.Part0168
import Cloud.Late.Part0169
import Cloud.Late.Part0170
import Cloud.Late.Part0171
import Cloud.Late.Part0172
import Cloud.Late.Part0173
import Cloud.Late.Part0174
import Cloud.Late.Part0175
import Cloud.Late.Part0176
import Cloud.Late.Part0177
import Cloud.Late.Part0178
import Cloud.Late.Part0179
import Cloud.Late.Part0180
import Cloud.Late.Part0181
import Cloud.Late.Part0182
import Cloud.Late.Part0183
import Cloud.Late.Part0184
import Cloud.Late.Part0185
import Cloud.Late.Part0186
import Cloud.Late.Part0187
import Cloud.Late.Part0188
import Cloud.Late.Part0189
import Cloud.Late.Part0190
import Cloud.Late.Part0191
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def Gaps05 : Prop := True
theorem group05 (stop : Gaps05) (i : Nat) (hi : i < 32) : Good (decode (32*5+i)) := by
  interval_cases i
  · exact Part0160.route (trivial)
  · exact Part0161.route (trivial)
  · exact Part0162.route (trivial)
  · exact Part0163.route (trivial)
  · exact Part0164.route (trivial)
  · exact Part0165.route (trivial)
  · exact Part0166.route (trivial)
  · exact Part0167.route (trivial)
  · exact Part0168.route (trivial)
  · exact Part0169.route (trivial)
  · exact Part0170.route (trivial)
  · exact Part0171.route (trivial)
  · exact Part0172.route (trivial)
  · exact Part0173.route (trivial)
  · exact Part0174.route (trivial)
  · exact Part0175.route (trivial)
  · exact Part0176.route (trivial)
  · exact Part0177.route (trivial)
  · exact Part0178.route (trivial)
  · exact Part0179.route (trivial)
  · exact Part0180.route (trivial)
  · exact Part0181.route (trivial)
  · exact Part0182.route (trivial)
  · exact Part0183.route (trivial)
  · exact Part0184.route (trivial)
  · exact Part0185.route (trivial)
  · exact Part0186.route (trivial)
  · exact Part0187.route (trivial)
  · exact Part0188.route (trivial)
  · exact Part0189.route (trivial)
  · exact Part0190.route (trivial)
  · exact Part0191.route (trivial)
end FifthStrict.CloudLate
