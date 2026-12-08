import Cloud.Entry.MixedCore
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0626
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b64 : Box := [(56593902016227524,75458536021636699),(226375608064910089,282969510081137611),(0,113187804032455044),(0,43515148693940453),(-17221764975064777,0),(21757574346970226,43515148693940453),(-17221764975064777,0),(0,43515148693940453),(0,34443529950129554)]
private def batchRows_Mixed0626B001 : List (Box × DirectRoute.IntegerPacket) := [(b64,⟨#[.corner [5,8496267930929152,5,0,2,8,5,4,0,15556957823369472,4,0,2,8,3,0,10673053764250624,5,0,2,8,3,5,0,32307819417268224,5,0,2,8,3,4,0,5023495102110464,5,0,2,8,3,6,0] [5,0,0]],[9]⟩)]
private theorem batchOK_Mixed0626B001 : fastBatchCheck 626 batchRows_Mixed0626B001 = true := by native_decide
theorem t64 : SemanticRoute.Enters reachableHybrid b64 := checked_of_batch batchOK_Mixed0626B001 0 rfl
end FifthStrict.CloudEntry.Mixed0626
