import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14360
def cn : Cut := ⟨14360,[(62489100142917890,63078619955586927),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16488161809813373,16658142859399078),(-7265432098855454,-6996342021120067),(7649147231356719,7819128280942424),(-9149062643003164,-8879972565267777),(2889677842956982,3059658892542687),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨17909036471940478,[0, 9, 2, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨19942364361858974,[8, 10, 3, 6, 12, 0, 9, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨34206193204128483,[0, 9, 7, 8, 10, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := (.branch (0,3) (.branch (0,0) (.branch (1,0) .done (.branch (1,3) .done (.branch (2,0) .done .done))) .done) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14360
