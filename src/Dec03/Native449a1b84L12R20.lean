import Dec03.Native449a1b84L12R12
import Dec03.Native449a1b84L13R20
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb12_20 : Box := [(0,18864634005409174),(198078657056796327,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(-21757574346970227,0),(-17221764975064777,0),(-21757574346970227,0),(-34443529950129554,0)]
def tgb12_20 : Plan := .split 3 tgb12_12 tgb13_20
theorem okb12_20 : valid tgb12_20 bxb12_20 = true := Bool.and_eq_true_iff.mpr ⟨okb12_12,okb13_20⟩
end FifthStrict.Native449a1b84
