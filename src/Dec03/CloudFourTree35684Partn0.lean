import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35684
def cn0 : Cut := ⟨35684,[(61310060517579817,62489100142917890),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨21437722360366098,[0, 9, 2, 8, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12476918396352742,[0, 9, 7, 2, 8, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25217254496638207,[0, 9, 2, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12925698784570887,[0, 7, 2, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
end FifthStrict.CloudFourTree35684
