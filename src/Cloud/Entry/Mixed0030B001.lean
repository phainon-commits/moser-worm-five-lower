import Cloud.Entry.MixedCore
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0030
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b64 : Box := [(56593902016227524,75458536021636699),(0,56593902016227522),(0,113187804032455044),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554),(21757574346970226,43515148693940453),(0,34443529950129554)]
private def batchRows_Mixed0030B001 : List (Box × DirectRoute.IntegerPacket) := [(b64,⟨#[.fan [3,64624426452676352,5,4,0,2,10,11,0,6279947162095872,5,0,9,1,10,11,0,1153220423155712,4,4,0,9,10,0]],[9,9,2]⟩)]
private theorem batchOK_Mixed0030B001 : fastBatchCheck 30 batchRows_Mixed0030B001 = true := by native_decide
theorem t64 : SemanticRoute.Enters reachableHybrid b64 := checked_of_batch batchOK_Mixed0030B001 0 rfl
end FifthStrict.CloudEntry.Mixed0030
