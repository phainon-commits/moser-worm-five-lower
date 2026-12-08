import Cloud.Entry.MixedCore
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0266
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b193 : Box := [(56593902016227524,75458536021636699),(113187804032455044,169781706048682566),(0,56593902016227522),(-43515148693940453,0),(17221764975064777,34443529950129554),(-43515148693940453,0),(-17221764975064777,0),(-43515148693940453,0),(0,34443529950129554)]
def b194 : Box := [(56593902016227524,75458536021636699),(113187804032455044,169781706048682566),(56593902016227522,113187804032455044),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
private def batchRows_Mixed0266B003 : List (Box × DirectRoute.IntegerPacket) := [(b193,⟨#[.fan [1,72057594037927936,4,4,0,8,1,0]],[9]⟩),(b194,⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩)]
private theorem batchOK_Mixed0266B003 : fastBatchCheck 266 batchRows_Mixed0266B003 = true := by native_decide
theorem t193 : SemanticRoute.Enters reachableHybrid b193 := checked_of_batch batchOK_Mixed0266B003 0 rfl
theorem t194 : SemanticRoute.Enters reachableHybrid b194 := checked_of_batch batchOK_Mixed0266B003 1 rfl
end FifthStrict.CloudEntry.Mixed0266
