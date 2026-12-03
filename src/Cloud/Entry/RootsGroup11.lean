import Cloud.Entry.Mixed0352
import Cloud.Entry.Mixed0353
import Cloud.Entry.Mixed0354
import Cloud.Entry.Mixed0355
import Cloud.Entry.Mixed0357
import Cloud.Entry.Mixed0358
import Cloud.Entry.Mixed0359
import Cloud.Entry.Mixed0362
import Cloud.Entry.Mixed0364
import Cloud.Entry.Mixed0366
import Cloud.Entry.Mixed0368
import Cloud.Entry.Mixed0369
import Cloud.Entry.Mixed0370
import Cloud.Entry.Mixed0371
import Cloud.Entry.Mixed0372
import Cloud.Entry.Mixed0378
import Cloud.Entry.Mixed0380
import Cloud.Entry.Mixed0382
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots000
import Dec03.OriginalPureRoots002
import Dec03.OriginalPureRoots004
import Dec03.OriginalPureRoots016
import Dec03.OriginalPureRoots023
import Dec03.OriginalPureRoots052
import Dec03.OriginalPureRoots088
import Dec03.OriginalPureRoots122
import Dec03.OriginalPureRoots131
import Dec03.OriginalPureRoots170
import Dec03.OriginalPureRoots176
import Dec03.OriginalPureRoots248
import Dec03.OriginalPureRoots281
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup11 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*11+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact castRoot source Mixed0352.located Mixed0352.enters
  · exact castRoot source Mixed0353.located Mixed0353.enters
  · exact castRoot source Mixed0354.located Mixed0354.enters
  · exact castRoot source Mixed0355.located Mixed0355.enters
  · exact SemanticRoute.closed_root (OriginalPure356.strict b source)
  · exact castRoot source Mixed0357.located Mixed0357.enters
  · exact castRoot source Mixed0358.located Mixed0358.enters
  · exact castRoot source Mixed0359.located Mixed0359.enters
  · exact SemanticRoute.closed_root (OriginalPure360.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure361.strict b source)
  · exact castRoot source Mixed0362.located Mixed0362.enters
  · exact SemanticRoute.closed_root (OriginalPure363.strict b source)
  · exact castRoot source Mixed0364.located Mixed0364.enters
  · exact SemanticRoute.closed_root (OriginalPure365.strict b source)
  · exact castRoot source Mixed0366.located Mixed0366.enters
  · exact SemanticRoute.closed_root (OriginalPure367.strict b source)
  · exact castRoot source Mixed0368.located Mixed0368.enters
  · exact castRoot source Mixed0369.located Mixed0369.enters
  · exact castRoot source Mixed0370.located Mixed0370.enters
  · exact castRoot source Mixed0371.located Mixed0371.enters
  · exact castRoot source Mixed0372.located Mixed0372.enters
  · exact SemanticRoute.closed_root (OriginalPure373.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure374.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure375.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure376.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure377.strict b source)
  · exact castRoot source Mixed0378.located Mixed0378.enters
  · exact SemanticRoute.closed_root (OriginalPure379.strict b source)
  · exact castRoot source Mixed0380.located Mixed0380.enters
  · exact SemanticRoute.closed_root (OriginalPure381.strict b source)
  · exact castRoot source Mixed0382.located Mixed0382.enters
  · exact SemanticRoute.closed_root (OriginalPure383.strict b source)
end FifthStrict.CloudEntry
