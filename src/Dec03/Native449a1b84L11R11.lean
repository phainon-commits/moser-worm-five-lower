import Dec03.NativePartition
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb11_11 : Box := [(0,18864634005409174),(198078657056796327,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(-21757574346970227,0),(-34443529950129554,-17221764975064777),(-21757574346970227,0),(-34443529950129554,0)]
def tgb11_11 : Plan := (.reject (.plain [⟨⟨72057594037927936,[0, 7, 8, 1]⟩,.terminal⟩]))
theorem okb11_11 : valid tgb11_11 bxb11_11 = true := by decide +kernel
#print axioms okb11_11
end FifthStrict.Native449a1b84
