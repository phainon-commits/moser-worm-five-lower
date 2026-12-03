import Cloud.Entry.Mixed0576
import Cloud.Entry.Mixed0577
import Cloud.Entry.Mixed0578
import Cloud.Entry.Mixed0579
import Cloud.Entry.Mixed0580
import Cloud.Entry.Mixed0582
import Cloud.Entry.Mixed0586
import Cloud.Entry.Mixed0588
import Cloud.Entry.Mixed0589
import Cloud.Entry.Mixed0590
import Cloud.Entry.Mixed0593
import Cloud.Entry.Mixed0595
import Cloud.Entry.Mixed0597
import Cloud.Entry.Mixed0600
import Cloud.Entry.Mixed0601
import Cloud.Entry.Mixed0604
import Cloud.Entry.Mixed0606
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots008
import Dec03.OriginalPureRoots017
import Dec03.OriginalPureRoots020
import Dec03.OriginalPureRoots032
import Dec03.OriginalPureRoots039
import Dec03.OriginalPureRoots093
import Dec03.OriginalPureRoots094
import Dec03.OriginalPureRoots105
import Dec03.OriginalPureRoots106
import Dec03.OriginalPureRoots164
import Dec03.OriginalPureRoots283
import Dec03.OriginalPureRoots301
import Dec03.OriginalPureRoots486
import Dec03.OriginalPureRoots493
import Dec03.OriginalPureRoots515
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup18 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*18+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact castRoot source Mixed0576.located Mixed0576.enters
  · exact castRoot source Mixed0577.located Mixed0577.enters
  · exact castRoot source Mixed0578.located Mixed0578.enters
  · exact castRoot source Mixed0579.located Mixed0579.enters
  · exact castRoot source Mixed0580.located Mixed0580.enters
  · exact SemanticRoute.closed_root (OriginalPure581.strict b source)
  · exact castRoot source Mixed0582.located Mixed0582.enters
  · exact SemanticRoute.closed_root (OriginalPure583.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure584.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure585.strict b source)
  · exact castRoot source Mixed0586.located Mixed0586.enters
  · exact SemanticRoute.closed_root (OriginalPure587.strict b source)
  · exact castRoot source Mixed0588.located Mixed0588.enters
  · exact castRoot source Mixed0589.located Mixed0589.enters
  · exact castRoot source Mixed0590.located Mixed0590.enters
  · exact SemanticRoute.closed_root (OriginalPure591.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure592.strict b source)
  · exact castRoot source Mixed0593.located Mixed0593.enters
  · exact SemanticRoute.closed_root (OriginalPure594.strict b source)
  · exact castRoot source Mixed0595.located Mixed0595.enters
  · exact SemanticRoute.closed_root (OriginalPure596.strict b source)
  · exact castRoot source Mixed0597.located Mixed0597.enters
  · exact SemanticRoute.closed_root (OriginalPure598.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure599.strict b source)
  · exact castRoot source Mixed0600.located Mixed0600.enters
  · exact castRoot source Mixed0601.located Mixed0601.enters
  · exact SemanticRoute.closed_root (OriginalPure602.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure603.strict b source)
  · exact castRoot source Mixed0604.located Mixed0604.enters
  · exact SemanticRoute.closed_root (OriginalPure605.strict b source)
  · exact castRoot source Mixed0606.located Mixed0606.enters
  · exact SemanticRoute.closed_root (OriginalPure607.strict b source)
end FifthStrict.CloudEntry
