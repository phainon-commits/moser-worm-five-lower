import Dec03.Native449a1b84L11R11
import Dec03.Native449a1b84L12R20
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb11_20 : Box := [(0,18864634005409174),(198078657056796327,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(-21757574346970227,0),(-34443529950129554,0),(-21757574346970227,0),(-34443529950129554,0)]
def tgb11_20 : Plan := .split 6 tgb11_11 tgb12_20
theorem okb11_20 : valid tgb11_20 bxb11_20 = true := Bool.and_eq_true_iff.mpr ⟨okb11_11,okb12_20⟩
end FifthStrict.Native449a1b84
