import Cloud.Late.Part0992
import Cloud.Late.Part0993
import Cloud.Late.Part0994
import Cloud.Late.Part0995
import Cloud.Late.Part0996
import Cloud.Late.Part0997
import Cloud.Late.Part0998
import Cloud.Late.Part0999
import Cloud.Late.Part1000
import Cloud.Late.Part1001
import Cloud.Late.Part1002
import Cloud.Late.Part1003
import Cloud.Late.Part1004
import Cloud.Late.Part1005
import Cloud.Late.Part1006
import Cloud.Late.Part1007
import Cloud.Late.Part1008
import Cloud.Late.Part1009
import Cloud.Late.Part1010
import Cloud.Late.Part1011
import Cloud.Late.Part1012
import Cloud.Late.Part1013
import Cloud.Late.Part1014
import Cloud.Late.Part1015
import Cloud.Late.Part1016
import Cloud.Late.Part1017
import Cloud.Late.Part1018
import Cloud.Late.Part1019
import Cloud.Late.Part1020
import Cloud.Late.Part1021
import Cloud.Late.Part1022
import Cloud.Late.Part1023
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def Gaps31 : Prop := Part0992.Holes ∧ True
theorem group31 (stop : Gaps31) (i : Nat) (hi : i < 32) : Good (decode (32*31+i)) := by
  interval_cases i
  · exact Part0992.route (stop.1)
  · exact Part0993.route (trivial)
  · exact Part0994.route (trivial)
  · exact Part0995.route (trivial)
  · exact Part0996.route (trivial)
  · exact Part0997.route (trivial)
  · exact Part0998.route (trivial)
  · exact Part0999.route (trivial)
  · exact Part1000.route (trivial)
  · exact Part1001.route (trivial)
  · exact Part1002.route (trivial)
  · exact Part1003.route (trivial)
  · exact Part1004.route (trivial)
  · exact Part1005.route (trivial)
  · exact Part1006.route (trivial)
  · exact Part1007.route (trivial)
  · exact Part1008.route (trivial)
  · exact Part1009.route (trivial)
  · exact Part1010.route (trivial)
  · exact Part1011.route (trivial)
  · exact Part1012.route (trivial)
  · exact Part1013.route (trivial)
  · exact Part1014.route (trivial)
  · exact Part1015.route (trivial)
  · exact Part1016.route (trivial)
  · exact Part1017.route (trivial)
  · exact Part1018.route (trivial)
  · exact Part1019.route (trivial)
  · exact Part1020.route (trivial)
  · exact Part1021.route (trivial)
  · exact Part1022.route (trivial)
  · exact Part1023.route (trivial)
end FifthStrict.CloudLate
