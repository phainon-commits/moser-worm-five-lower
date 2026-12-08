import Cloud.Entry.MixedCore
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0778
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b192 : Box := [(56593902016227524,75458536021636699),(339563412097365133,396157314113592655),(56593902016227522,113187804032455044),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
private def batchRows_Mixed0778B003 : List (Box × DirectRoute.IntegerPacket) := [(b192,⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩)]
private theorem batchOK_Mixed0778B003 : fastBatchCheck 778 batchRows_Mixed0778B003 = true := by native_decide
theorem t192 : SemanticRoute.Enters reachableHybrid b192 := checked_of_batch batchOK_Mixed0778B003 0 rfl
end FifthStrict.CloudEntry.Mixed0778
