import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14457
def cn : Cut := ⟨14457,[(62489100142917890,63078619955586927),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16488161809813373,16658142859399078),(-6996342021120067,-6727251943384680),(7479166181771014,7649147231356719),(-9149062643003164,-8879972565267777),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨15013941983078470,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨2450808837187167,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩,⟨⟨38572471521619395,[0, 9, 7, 8, 10, 1, 3, 11, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨16020371696042902,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩]
def tn : CornerProof.Search := (.branch (0,3) (.branch (2,0) .done .done) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14457
