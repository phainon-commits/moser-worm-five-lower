import Cloud.Entry.MixedCore
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0818
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b129 : Box := [(56593902016227524,75458536021636699),(339563412097365133,396157314113592655),(56593902016227522,113187804032455044),(-21757574346970227,0),(-17221764975064777,0),(0,43515148693940453),(-34443529950129554,0),(0,21757574346970226),(0,34443529950129554)]
def b130 : Box := [(56593902016227524,75458536021636699),(339563412097365133,396157314113592655),(0,113187804032455044),(-21757574346970227,0),(-17221764975064777,0),(0,43515148693940453),(-34443529950129554,0),(21757574346970226,43515148693940453),(0,34443529950129554)]
private def batchRows_Mixed0818B002 : List (Box × DirectRoute.IntegerPacket) := [(b129,⟨#[.fan [1,72057594037927936,4,0,2,1,11,0]],[9]⟩),(b130,⟨#[.fan [1,72057594037927936,5,0,2,10,11,4,0]],[9,9,2]⟩)]
private theorem batchOK_Mixed0818B002 : fastBatchCheck 818 batchRows_Mixed0818B002 = true := by native_decide
theorem t129 : SemanticRoute.Enters reachableHybrid b129 := checked_of_batch batchOK_Mixed0818B002 0 rfl
theorem t130 : SemanticRoute.Enters reachableHybrid b130 := checked_of_batch batchOK_Mixed0818B002 1 rfl
end FifthStrict.CloudEntry.Mixed0818
