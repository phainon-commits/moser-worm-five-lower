import Cloud.Entry.Mixed0384
import Cloud.Entry.Mixed0385
import Cloud.Entry.Mixed0386
import Cloud.Entry.Mixed0390
import Cloud.Entry.Mixed0394
import Cloud.Entry.Mixed0396
import Cloud.Entry.Mixed0398
import Cloud.Entry.Mixed0399
import Cloud.Entry.Mixed0402
import Cloud.Entry.Mixed0403
import Cloud.Entry.Mixed0404
import Cloud.Entry.Mixed0406
import Cloud.Entry.Mixed0407
import Cloud.Entry.Mixed0408
import Cloud.Entry.Mixed0410
import Cloud.Entry.Mixed0414
import Cloud.Entry.Mixed0415
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots116
import Dec03.OriginalPureRoots206
import Dec03.OriginalPureRoots214
import Dec03.OriginalPureRoots249
import Dec03.OriginalPureRoots257
import Dec03.OriginalPureRoots315
import Dec03.OriginalPureRoots318
import Dec03.OriginalPureRoots325
import Dec03.OriginalPureRoots341
import Dec03.OriginalPureRoots342
import Dec03.OriginalPureRoots354
import Dec03.OriginalPureRoots469
import Dec03.OriginalPureRoots487
import Dec03.OriginalPureRoots546
import Dec03.OriginalPureRoots577
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup12 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*12+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact castRoot source Mixed0384.located Mixed0384.enters
  · exact castRoot source Mixed0385.located Mixed0385.enters
  · exact castRoot source Mixed0386.located Mixed0386.enters
  · exact SemanticRoute.closed_root (OriginalPure387.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure388.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure389.strict b source)
  · exact castRoot source Mixed0390.located Mixed0390.enters
  · exact SemanticRoute.closed_root (OriginalPure391.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure392.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure393.strict b source)
  · exact castRoot source Mixed0394.located Mixed0394.enters
  · exact SemanticRoute.closed_root (OriginalPure395.strict b source)
  · exact castRoot source Mixed0396.located Mixed0396.enters
  · exact SemanticRoute.closed_root (OriginalPure397.strict b source)
  · exact castRoot source Mixed0398.located Mixed0398.enters
  · exact castRoot source Mixed0399.located Mixed0399.enters
  · exact SemanticRoute.closed_root (OriginalPure400.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure401.strict b source)
  · exact castRoot source Mixed0402.located Mixed0402.enters
  · exact castRoot source Mixed0403.located Mixed0403.enters
  · exact castRoot source Mixed0404.located Mixed0404.enters
  · exact SemanticRoute.closed_root (OriginalPure405.strict b source)
  · exact castRoot source Mixed0406.located Mixed0406.enters
  · exact castRoot source Mixed0407.located Mixed0407.enters
  · exact castRoot source Mixed0408.located Mixed0408.enters
  · exact SemanticRoute.closed_root (OriginalPure409.strict b source)
  · exact castRoot source Mixed0410.located Mixed0410.enters
  · exact SemanticRoute.closed_root (OriginalPure411.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure412.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure413.strict b source)
  · exact castRoot source Mixed0414.located Mixed0414.enters
  · exact castRoot source Mixed0415.located Mixed0415.enters
end FifthStrict.CloudEntry
