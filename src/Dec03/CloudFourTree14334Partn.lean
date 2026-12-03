import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14334
def cn : Cut := ⟨14334,[(62489100142917890,63078619955586927),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16488161809813373,16658142859399078),(-7265432098855454,-6996342021120067),(7819128280942424,7989109330528129),(-9418152720738551,-9149062643003164),(2889677842956982,3059658892542687),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨1391730313804787,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2848397129851767,[0, 9, 2, 10, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨33488806211142140,[8, 10, 3, 11, 6, 12, 0, 9, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8732052439264288,[0, 9, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨25596607943864952,[8, 10, 1, 6, 12, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩]
def tn : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14334
