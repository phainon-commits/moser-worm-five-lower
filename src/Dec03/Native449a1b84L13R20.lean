import Dec03.NativePartition
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb13_20 : Box := [(0,18864634005409174),(198078657056796327,226375608064910089),(113187804032455044,226375608064910089),(21757574346970226,43515148693940453),(-34443529950129554,0),(-21757574346970227,0),(-17221764975064777,0),(-21757574346970227,0),(-34443529950129554,0)]
def tgb13_20 : Plan := (.split 2 (.reject (.plain [⟨⟨72057594037927936,[0, 9, 1, 10]⟩,.terminal⟩])) (.split 5 (.reject (.plain [⟨⟨47970688694200320,[7, 3, 1, 4, 6]⟩,.terminal⟩,⟨⟨5997149263302144,[8, 3, 1, 6, 0]⟩,.terminal⟩,⟨⟨18089756080425472,[8, 3, 4, 6, 0]⟩,.terminal⟩])) (.split 3 (.split 1 (.reject (.plain [⟨⟨33640533405339392,[8, 3, 1, 6, 0]⟩,.terminal⟩,⟨⟨38417060632588544,[8, 3, 4, 6, 0]⟩,.terminal⟩])) (.split 6 (.reject (.plain [⟨⟨46300580753190912,[7, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨24317014915528704,[8, 3, 1, 6, 0]⟩,.terminal⟩,⟨⟨1439998369208320,[8, 3, 1, 4, 0]⟩,.terminal⟩])) (.split 4 (.reject (.plain [⟨⟨72057594037927936,[2, 3, 1, 0]⟩,.terminal⟩])) (.reject (.plain [⟨⟨33286179881284096,[0, 8, 3, 4, 6]⟩,.terminal⟩,⟨⟨38771414156643840,[0, 8, 3, 1, 6]⟩,.terminal⟩]))))) (.split 0 (.reject (.plain [⟨⟨55179950008909824,[7, 3, 4, 6, 0]⟩,.terminal⟩,⟨⟨16877644029018112,[3, 4, 6, 0]⟩,.terminal⟩])) (.reject (.plain [⟨⟨9388675237080320,[2, 3, 1, 0]⟩,.terminal⟩,⟨⟨62668918800847616,[7, 3, 4, 6, 0]⟩,.terminal⟩]))))))
theorem okb13_20 : valid tgb13_20 bxb13_20 = true := by decide +kernel
#print axioms okb13_20
end FifthStrict.Native449a1b84
