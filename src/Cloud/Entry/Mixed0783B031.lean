import Cloud.Entry.MixedCore
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0783
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b1984 : Box := [(56593902016227524,75458536021636699),(424454265121706416,452751216129820178),(0,113187804032455044),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(17221764975064777,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
private def batchRows_Mixed0783B031 : List (Box × DirectRoute.IntegerPacket) := [(b1984,⟨#[.fan [1,72057594037927936,3,0,1,8,0],.fan [2,43107376607277824,3,0,1,8,0,28950217430650112,4,0,1,7,8,0]],[9,10,1,9,6,9,6]⟩)]
private theorem batchOK_Mixed0783B031 : fastBatchCheck 783 batchRows_Mixed0783B031 = true := by native_decide
theorem t1984 : SemanticRoute.Enters reachableHybrid b1984 := checked_of_batch batchOK_Mixed0783B031 0 rfl
end FifthStrict.CloudEntry.Mixed0783
