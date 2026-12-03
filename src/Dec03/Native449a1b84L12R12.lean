import Dec03.NativePartition
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb12_12 : Box := [(0,18864634005409174),(198078657056796327,226375608064910089),(113187804032455044,226375608064910089),(0,21757574346970226),(-34443529950129554,0),(-21757574346970227,0),(-17221764975064777,0),(-21757574346970227,0),(-34443529950129554,0)]
def tgb12_12 : Plan := (.reject (.plain [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩]))
theorem okb12_12 : valid tgb12_12 bxb12_12 = true := by decide +kernel
#print axioms okb12_12
end FifthStrict.Native449a1b84
