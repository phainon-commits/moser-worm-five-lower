import Dec03.Native449a1b84L2R9
import Dec03.Native449a1b84L10R20
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb2_20 : Box := [(0,18864634005409174),(198078657056796327,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def tgb2_20 : Plan := .split 7 tgb2_9 tgb10_20
theorem okb2_20 : valid tgb2_20 bxb2_20 = true := Bool.and_eq_true_iff.mpr ⟨okb2_9,okb10_20⟩
end FifthStrict.Native449a1b84
