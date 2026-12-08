import Cloud.Entry.MixedCore
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0129
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b512 : Box := [(70742377520284405,75458536021636699),(84890853024341283,113187804032455044),(222838489188895868,226375608064910089),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,0),(-17221764975064777,0),(-2719696793371279,0),(-4305441243766195,0)]
private def batchRows_Mixed0129B008 : List (Box × DirectRoute.IntegerPacket) := [(b512,⟨#[.fan [4,13861124312871168,7,0,8,2,12,1,3,10,2,0,3,1,1,8,1,0,0,3789038179182336,6,2,1,3,7,0,8,2,0,2,1,1,1,1,0,0,14598370498147072,5,0,8,5,1,7,0,39809061047727360,7,12,1,3,7,0,8,2,2,1,5,1,1,3,1,0,0],.fan [1,72057594037927936,6,7,0,8,2,5,1,2,2,5,1,1,2,1,0,0],.fan [1,72057594037927936,6,7,0,8,2,5,1,2,0,2,1,1,0,1,0,0],.fan [1,72057594037927936,7,1,3,4,10,0,2,12,0],.corner [1,72057594037927936,6,0,2,12,1,3,4,0] [2,9,12,0,0,0,0],.fan [2,33863279459982336,6,0,2,12,1,3,4,0,38194314577945600,6,2,1,3,4,10,0,0],.fan [1,72057594037927936,6,1,3,4,0,8,5,0],.corner [1,72057594037927936,6,7,0,8,2,5,1,2,2,5,1,1,2,1,0,0] [8,0,0],.fan [1,72057594037927936,5,0,2,1,3,4,0]],[9,10,11,1,12,13,14,3,15,16,6,15,10,16,1,6,3,8,8,17,4,4,5]⟩)]
private theorem batchOK_Mixed0129B008 : fastBatchCheck 129 batchRows_Mixed0129B008 = true := by native_decide
theorem t512 : SemanticRoute.Enters reachableHybrid b512 := checked_of_batch batchOK_Mixed0129B008 0 rfl
end FifthStrict.CloudEntry.Mixed0129
