import Cloud.Entry.Mixed0768
import Cloud.Entry.Mixed0770
import Cloud.Entry.Mixed0771
import Cloud.Entry.Mixed0772
import Cloud.Entry.Mixed0773
import Cloud.Entry.Mixed0774
import Cloud.Entry.Mixed0775
import Cloud.Entry.Mixed0776
import Cloud.Entry.Mixed0778
import Cloud.Entry.Mixed0779
import Cloud.Entry.Mixed0780
import Cloud.Entry.Mixed0781
import Cloud.Entry.Mixed0782
import Cloud.Entry.Mixed0783
import Cloud.Entry.Mixed0784
import Cloud.Entry.Mixed0786
import Cloud.Entry.Mixed0788
import Cloud.Entry.Mixed0789
import Cloud.Entry.Mixed0790
import Cloud.Entry.Mixed0791
import Cloud.Entry.Mixed0792
import Cloud.Entry.Mixed0793
import Cloud.Entry.Mixed0795
import Cloud.Entry.Mixed0796
import Cloud.Entry.Mixed0797
import Cloud.Entry.Mixed0798
import Cloud.Entry.Mixed0799
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots173
import Dec03.OriginalPureRoots189
import Dec03.OriginalPureRoots245
import Dec03.OriginalPureRoots360
import Dec03.OriginalPureRoots491
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup24 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*24+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact castRoot source Mixed0768.located Mixed0768.enters
  · exact SemanticRoute.closed_root (OriginalPure769.strict b source)
  · exact castRoot source Mixed0770.located Mixed0770.enters
  · exact castRoot source Mixed0771.located Mixed0771.enters
  · exact castRoot source Mixed0772.located Mixed0772.enters
  · exact castRoot source Mixed0773.located Mixed0773.enters
  · exact castRoot source Mixed0774.located Mixed0774.enters
  · exact castRoot source Mixed0775.located Mixed0775.enters
  · exact castRoot source Mixed0776.located Mixed0776.enters
  · exact SemanticRoute.closed_root (OriginalPure777.strict b source)
  · exact castRoot source Mixed0778.located Mixed0778.enters
  · exact castRoot source Mixed0779.located Mixed0779.enters
  · exact castRoot source Mixed0780.located Mixed0780.enters
  · exact castRoot source Mixed0781.located Mixed0781.enters
  · exact castRoot source Mixed0782.located Mixed0782.enters
  · exact castRoot source Mixed0783.located Mixed0783.enters
  · exact castRoot source Mixed0784.located Mixed0784.enters
  · exact SemanticRoute.closed_root (OriginalPure785.strict b source)
  · exact castRoot source Mixed0786.located Mixed0786.enters
  · exact SemanticRoute.closed_root (OriginalPure787.strict b source)
  · exact castRoot source Mixed0788.located Mixed0788.enters
  · exact castRoot source Mixed0789.located Mixed0789.enters
  · exact castRoot source Mixed0790.located Mixed0790.enters
  · exact castRoot source Mixed0791.located Mixed0791.enters
  · exact castRoot source Mixed0792.located Mixed0792.enters
  · exact castRoot source Mixed0793.located Mixed0793.enters
  · exact SemanticRoute.closed_root (OriginalPure794.strict b source)
  · exact castRoot source Mixed0795.located Mixed0795.enters
  · exact castRoot source Mixed0796.located Mixed0796.enters
  · exact castRoot source Mixed0797.located Mixed0797.enters
  · exact castRoot source Mixed0798.located Mixed0798.enters
  · exact castRoot source Mixed0799.located Mixed0799.enters
end FifthStrict.CloudEntry
