import Dec03.NativePartition
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb2_9 : Box := [(0,18864634005409174),(198078657056796327,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,-21757574346970227),(-34443529950129554,0)]
def tgb2_9 : Plan := (.split 3 (.split 4 (.reject (.plain [⟨⟨72057594037927936,[2, 3, 1, 0]⟩,.terminal⟩])) (.split 3 (.split 2 (.reject (.plain [⟨⟨72057594037927936,[0, 9, 1, 10]⟩,.terminal⟩])) (.split 8 (.reject (.plain [⟨⟨72057594037927936,[11, 12, 1, 4, 0]⟩,.terminal⟩])) (.reject (.plain [⟨⟨72057594037927936,[11, 2, 3, 1, 4]⟩,.terminal⟩])))) (.split 2 (.reject (.plain [⟨⟨72057594037927936,[0, 9, 1, 10]⟩,.terminal⟩])) (.reject (.plain [⟨⟨50098206356755456,[11, 2, 3, 4]⟩,.terminal⟩,⟨⟨6297491948911104,[11, 12, 3, 1, 4]⟩,.terminal⟩,⟨⟨9117512086832896,[11, 3, 1, 4, 10]⟩,.terminal⟩,⟨⟨6544383645428480,[11, 8, 1, 4, 6]⟩,.terminal⟩]))))) (.split 2 (.reject (.plain [⟨⟨72057594037927936,[0, 9, 1, 10]⟩,.terminal⟩])) (.reject (.plain [⟨⟨15474123732912896,[11, 3, 1, 4, 10]⟩,.terminal⟩,⟨⟨50391037963607808,[11, 2, 3, 4]⟩,.terminal⟩,⟨⟨6192432341407232,[11, 12, 3, 1, 4]⟩,.terminal⟩]))))
theorem okb2_9 : valid tgb2_9 bxb2_9 = true := by decide +kernel
#print axioms okb2_9
end FifthStrict.Native449a1b84
