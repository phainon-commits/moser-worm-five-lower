import Cloud.Entry.Mixed0256
import Cloud.Entry.Mixed0257
import Cloud.Entry.Mixed0258
import Cloud.Entry.Mixed0260
import Cloud.Entry.Mixed0261
import Cloud.Entry.Mixed0262
import Cloud.Entry.Mixed0263
import Cloud.Entry.Mixed0264
import Cloud.Entry.Mixed0266
import Cloud.Entry.Mixed0268
import Cloud.Entry.Mixed0269
import Cloud.Entry.Mixed0270
import Cloud.Entry.Mixed0271
import Cloud.Entry.Mixed0272
import Cloud.Entry.Mixed0273
import Cloud.Entry.Mixed0274
import Cloud.Entry.Mixed0275
import Cloud.Entry.Mixed0276
import Cloud.Entry.Mixed0278
import Cloud.Entry.Mixed0279
import Cloud.Entry.Mixed0280
import Cloud.Entry.Mixed0284
import Cloud.Entry.Mixed0286
import Cloud.Entry.RootsCore
import Dec03.OriginalPureRoots074
import Dec03.OriginalPureRoots127
import Dec03.OriginalPureRoots224
import Dec03.OriginalPureRoots231
import Dec03.OriginalPureRoots256
import Dec03.OriginalPureRoots277
import Dec03.OriginalPureRoots368
import Dec03.OriginalPureRoots464
import Dec03.OriginalPureRoots556
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem rootsGroup08 (j : Nat) (bj : j < 32) (b : Box)
    (source : AngleRoots.atRoot (32*8+j) = some b) : SemanticRoute.Enters reachableHybrid b := by
  interval_cases j
  · exact castRoot source Mixed0256.located Mixed0256.enters
  · exact castRoot source Mixed0257.located Mixed0257.enters
  · exact castRoot source Mixed0258.located Mixed0258.enters
  · exact SemanticRoute.closed_root (OriginalPure259.strict b source)
  · exact castRoot source Mixed0260.located Mixed0260.enters
  · exact castRoot source Mixed0261.located Mixed0261.enters
  · exact castRoot source Mixed0262.located Mixed0262.enters
  · exact castRoot source Mixed0263.located Mixed0263.enters
  · exact castRoot source Mixed0264.located Mixed0264.enters
  · exact SemanticRoute.closed_root (OriginalPure265.strict b source)
  · exact castRoot source Mixed0266.located Mixed0266.enters
  · exact SemanticRoute.closed_root (OriginalPure267.strict b source)
  · exact castRoot source Mixed0268.located Mixed0268.enters
  · exact castRoot source Mixed0269.located Mixed0269.enters
  · exact castRoot source Mixed0270.located Mixed0270.enters
  · exact castRoot source Mixed0271.located Mixed0271.enters
  · exact castRoot source Mixed0272.located Mixed0272.enters
  · exact castRoot source Mixed0273.located Mixed0273.enters
  · exact castRoot source Mixed0274.located Mixed0274.enters
  · exact castRoot source Mixed0275.located Mixed0275.enters
  · exact castRoot source Mixed0276.located Mixed0276.enters
  · exact SemanticRoute.closed_root (OriginalPure277.strict b source)
  · exact castRoot source Mixed0278.located Mixed0278.enters
  · exact castRoot source Mixed0279.located Mixed0279.enters
  · exact castRoot source Mixed0280.located Mixed0280.enters
  · exact SemanticRoute.closed_root (OriginalPure281.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure282.strict b source)
  · exact SemanticRoute.closed_root (OriginalPure283.strict b source)
  · exact castRoot source Mixed0284.located Mixed0284.enters
  · exact SemanticRoute.closed_root (OriginalPure285.strict b source)
  · exact castRoot source Mixed0286.located Mixed0286.enters
  · exact SemanticRoute.closed_root (OriginalPure287.strict b source)
end FifthStrict.CloudEntry
