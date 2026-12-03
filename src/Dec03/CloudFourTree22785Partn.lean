import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22785
def cn : Cut := ⟨22785,[(61899580330248853,62489100142917890),(312150740808254927,313035020527258482),(5305678314021330,5747818173523107),(16488161809813373,16658142859399078),(-6996342021120067,-6727251943384680),(7989109330528129,8159090380113834),(-11032693187150874,-10763603109415486),(2379734694199868,2549715743785573),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨2128347647231273,[0, 9, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14458697306761519,[0, 9, 2, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨2264714698529380,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨53205834385405762,[0, 9, 6, 7, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def tn : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (0,3) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22785
