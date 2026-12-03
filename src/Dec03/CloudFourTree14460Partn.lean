import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14460
def cn : Cut := ⟨14460,[(62489100142917890,63078619955586927),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16488161809813373,16658142859399078),(-6996342021120067,-6727251943384680),(7649147231356719,7819128280942424),(-9149062643003164,-8879972565267777),(2889677842956982,3059658892542687),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨23535729218750632,[0, 2, 10, 1, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17916496450536036,[0, 9, 8, 10, 1, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨30605368368641266,[0, 9, 7, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done (.branch (2,0) .done .done)) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14460
