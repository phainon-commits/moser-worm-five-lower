import Cloud.Entry.Mixed0960
import Cloud.Entry.Mixed0962
import Cloud.Entry.Mixed0964
import Cloud.Entry.Mixed0968
import Cloud.Entry.Mixed0970
import Cloud.Entry.Mixed0972
import Cloud.Entry.Mixed0976
import Cloud.Entry.Mixed0977
import Cloud.Entry.Mixed0978
import Cloud.Entry.Mixed0986
import Cloud.Entry.Mixed0988
import Cloud.Entry.Mixed0990
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots000
import Dec03.OriginalPureRoots001
import Dec03.OriginalPureRoots006
import Dec03.OriginalPureRoots055
import Dec03.OriginalPureRoots083
import Dec03.OriginalPureRoots115
import Dec03.OriginalPureRoots133
import Dec03.OriginalPureRoots138
import Dec03.OriginalPureRoots144
import Dec03.OriginalPureRoots145
import Dec03.OriginalPureRoots161
import Dec03.OriginalPureRoots180
import Dec03.OriginalPureRoots238
import Dec03.OriginalPureRoots299
import Dec03.OriginalPureRoots313
import Dec03.OriginalPureRoots367
import Dec03.OriginalPureRoots370
import Dec03.OriginalPureRoots485
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup30 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*30+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact castRoot source Mixed0960.located Mixed0960.enters
  · exact SemanticRoute.closed_root (OriginalPure961.strict b source)
  · exact castRoot source Mixed0962.located Mixed0962.enters
  · exact SemanticRoute.closed_root (OriginalPure963.strict b source)
  · exact castRoot source Mixed0964.located Mixed0964.enters
  · exact SemanticRoute.closed_root (OriginalPure965.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure966.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure967.strict b source)
  · exact castRoot source Mixed0968.located Mixed0968.enters
  · exact SemanticRoute.closed_root (OriginalPure969.strict b source)
  · exact castRoot source Mixed0970.located Mixed0970.enters
  · exact SemanticRoute.closed_root (OriginalPure971.strict b source)
  · exact castRoot source Mixed0972.located Mixed0972.enters
  · exact SemanticRoute.closed_root (OriginalPure973.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure974.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure975.strict b source)
  · exact castRoot source Mixed0976.located Mixed0976.enters
  · exact castRoot source Mixed0977.located Mixed0977.enters
  · exact castRoot source Mixed0978.located Mixed0978.enters
  · exact SemanticRoute.closed_root (OriginalPure979.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure980.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure981.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure982.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure983.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure984.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure985.strict b source)
  · exact castRoot source Mixed0986.located Mixed0986.enters
  · exact SemanticRoute.closed_root (OriginalPure987.strict b source)
  · exact castRoot source Mixed0988.located Mixed0988.enters
  · exact SemanticRoute.closed_root (OriginalPure989.strict b source)
  · exact castRoot source Mixed0990.located Mixed0990.enters
  · exact SemanticRoute.closed_root (OriginalPure991.strict b source)
end FifthStrict.CloudEntry
