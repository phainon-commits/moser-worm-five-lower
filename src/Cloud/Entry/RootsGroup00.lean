import Cloud.Entry.Mixed0000
import Cloud.Entry.Mixed0001
import Cloud.Entry.Mixed0002
import Cloud.Entry.Mixed0003
import Cloud.Entry.Mixed0004
import Cloud.Entry.Mixed0005
import Cloud.Entry.Mixed0006
import Cloud.Entry.Mixed0007
import Cloud.Entry.Mixed0008
import Cloud.Entry.Mixed0009
import Cloud.Entry.Mixed0010
import Cloud.Entry.Mixed0011
import Cloud.Entry.Mixed0012
import Cloud.Entry.Mixed0013
import Cloud.Entry.Mixed0014
import Cloud.Entry.Mixed0015
import Cloud.Entry.Mixed0016
import Cloud.Entry.Mixed0017
import Cloud.Entry.Mixed0018
import Cloud.Entry.Mixed0019
import Cloud.Entry.Mixed0020
import Cloud.Entry.Mixed0021
import Cloud.Entry.Mixed0023
import Cloud.Entry.Mixed0024
import Cloud.Entry.Mixed0025
import Cloud.Entry.Mixed0026
import Cloud.Entry.Mixed0027
import Cloud.Entry.Mixed0029
import Cloud.Entry.Mixed0030
import Cloud.Entry.Mixed0031
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots446
import Dec03.OriginalPureRoots507
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup00 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*0+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact castRoot source Mixed0000.located Mixed0000.enters
  · exact castRoot source Mixed0001.located Mixed0001.enters
  · exact castRoot source Mixed0002.located Mixed0002.enters
  · exact castRoot source Mixed0003.located Mixed0003.enters
  · exact castRoot source Mixed0004.located Mixed0004.enters
  · exact castRoot source Mixed0005.located Mixed0005.enters
  · exact castRoot source Mixed0006.located Mixed0006.enters
  · exact castRoot source Mixed0007.located Mixed0007.enters
  · exact castRoot source Mixed0008.located Mixed0008.enters
  · exact castRoot source Mixed0009.located Mixed0009.enters
  · exact castRoot source Mixed0010.located Mixed0010.enters
  · exact castRoot source Mixed0011.located Mixed0011.enters
  · exact castRoot source Mixed0012.located Mixed0012.enters
  · exact castRoot source Mixed0013.located Mixed0013.enters
  · exact castRoot source Mixed0014.located Mixed0014.enters
  · exact castRoot source Mixed0015.located Mixed0015.enters
  · exact castRoot source Mixed0016.located Mixed0016.enters
  · exact castRoot source Mixed0017.located Mixed0017.enters
  · exact castRoot source Mixed0018.located Mixed0018.enters
  · exact castRoot source Mixed0019.located Mixed0019.enters
  · exact castRoot source Mixed0020.located Mixed0020.enters
  · exact castRoot source Mixed0021.located Mixed0021.enters
  · exact SemanticRoute.closed_root (OriginalPure22.strict b source)
  · exact castRoot source Mixed0023.located Mixed0023.enters
  · exact castRoot source Mixed0024.located Mixed0024.enters
  · exact castRoot source Mixed0025.located Mixed0025.enters
  · exact castRoot source Mixed0026.located Mixed0026.enters
  · exact castRoot source Mixed0027.located Mixed0027.enters
  · exact SemanticRoute.closed_root (OriginalPure28.strict b source)
  · exact castRoot source Mixed0029.located Mixed0029.enters
  · exact castRoot source Mixed0030.located Mixed0030.enters
  · exact castRoot source Mixed0031.located Mixed0031.enters
end FifthStrict.CloudEntry
