import Cloud.Entry.MixedCore
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0031
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b256 : Box := [(56593902016227524,75458536021636699),(56593902016227522,113187804032455044),(0,113187804032455044),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554),(21757574346970226,43515148693940453),(0,34443529950129554)]
private def batchRows_Mixed0031B004 : List (Box × DirectRoute.IntegerPacket) := [(b256,⟨#[.fan [1,72057594037927936,4,0,2,10,4,0],.fan [1,72057594037927936,4,0,9,1,10,0]],[9,10,2,9,7]⟩)]
private theorem batchOK_Mixed0031B004 : fastBatchCheck 31 batchRows_Mixed0031B004 = true := by native_decide
theorem t256 : SemanticRoute.Enters reachableHybrid b256 := checked_of_batch batchOK_Mixed0031B004 0 rfl
end FifthStrict.CloudEntry.Mixed0031
