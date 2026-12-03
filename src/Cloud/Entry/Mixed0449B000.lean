import Cloud.Entry.MixedCore
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0449
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b0 : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
theorem t0 : SemanticRoute.Enters reachableHybrid b0 :=
  checked 449 b0 ⟨#[.known 1],[9]⟩ (by decide +kernel)
end FifthStrict.CloudEntry.Mixed0449
