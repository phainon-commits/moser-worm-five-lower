import Cloud.Late.Part0800
import Cloud.Late.Part0801
import Cloud.Late.Part0802
import Cloud.Late.Part0803
import Cloud.Late.Part0804
import Cloud.Late.Part0805
import Cloud.Late.Part0806
import Cloud.Late.Part0807
import Cloud.Late.Part0808
import Cloud.Late.Part0809
import Cloud.Late.Part0810
import Cloud.Late.Part0811
import Cloud.Late.Part0812
import Cloud.Late.Part0813
import Cloud.Late.Part0814
import Cloud.Late.Part0815
import Cloud.Late.Part0816
import Cloud.Late.Part0817
import Cloud.Late.Part0818
import Cloud.Late.Part0819
import Cloud.Late.Part0820
import Cloud.Late.Part0821
import Cloud.Late.Part0822
import Cloud.Late.Part0823
import Cloud.Late.Part0824
import Cloud.Late.Part0825
import Cloud.Late.Part0826
import Cloud.Late.Part0827
import Cloud.Late.Part0828
import Cloud.Late.Part0829
import Cloud.Late.Part0830
import Cloud.Late.Part0831
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def Gaps25 : Prop := True
theorem group25 (stop : Gaps25) (i : Nat) (hi : i < 32) : Good (decode (32*25+i)) := by
  interval_cases i
  · exact Part0800.route (trivial)
  · exact Part0801.route (trivial)
  · exact Part0802.route (trivial)
  · exact Part0803.route (trivial)
  · exact Part0804.route (trivial)
  · exact Part0805.route (trivial)
  · exact Part0806.route (trivial)
  · exact Part0807.route (trivial)
  · exact Part0808.route (trivial)
  · exact Part0809.route (trivial)
  · exact Part0810.route (trivial)
  · exact Part0811.route (trivial)
  · exact Part0812.route (trivial)
  · exact Part0813.route (trivial)
  · exact Part0814.route (trivial)
  · exact Part0815.route (trivial)
  · exact Part0816.route (trivial)
  · exact Part0817.route (trivial)
  · exact Part0818.route (trivial)
  · exact Part0819.route (trivial)
  · exact Part0820.route (trivial)
  · exact Part0821.route (trivial)
  · exact Part0822.route (trivial)
  · exact Part0823.route (trivial)
  · exact Part0824.route (trivial)
  · exact Part0825.route (trivial)
  · exact Part0826.route (trivial)
  · exact Part0827.route (trivial)
  · exact Part0828.route (trivial)
  · exact Part0829.route (trivial)
  · exact Part0830.route (trivial)
  · exact Part0831.route (trivial)
end FifthStrict.CloudLate
