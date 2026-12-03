import Dec03.NativePartition
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb10_10 : Box := [(0,18864634005409174),(198078657056796327,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,-21757574346970227),(-34443529950129554,0),(-21757574346970227,0),(-34443529950129554,0)]
def tgb10_10 : Plan := (.reject (.plain [⟨⟨23181224296557056,[7, 3, 1, 4, 6]⟩,.terminal⟩,⟨⟨29864695747937280,[7, 2, 1, 4, 6]⟩,.terminal⟩,⟨⟨19011673993433600,[7, 8, 3, 1, 4]⟩,.terminal⟩]))
theorem okb10_10 : valid tgb10_10 bxb10_10 = true := by decide +kernel
#print axioms okb10_10
end FifthStrict.Native449a1b84
