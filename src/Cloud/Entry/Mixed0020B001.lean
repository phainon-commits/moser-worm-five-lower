import Cloud.Entry.MixedCore
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0020
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b64 : Box := [(56593902016227524,75458536021636699),(0,56593902016227522),(56593902016227522,113187804032455044),(-43515148693940453,0),(-17221764975064777,0),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0)]
private def batchRows_Mixed0020B001 : List (Box × DirectRoute.IntegerPacket) := [(b64,⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩)]
private theorem batchOK_Mixed0020B001 : fastBatchCheck 20 batchRows_Mixed0020B001 = true := by native_decide
theorem t64 : SemanticRoute.Enters reachableHybrid b64 := checked_of_batch batchOK_Mixed0020B001 0 rfl
end FifthStrict.CloudEntry.Mixed0020
