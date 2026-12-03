import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14377
def cn : Cut := ⟨14377,[(61899580330248853,62489100142917890),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16488161809813373,16658142859399078),(-6996342021120067,-6727251943384680),(7479166181771014,7649147231356719),(-9149062643003164,-8879972565267777),(2889677842956982,3059658892542687),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨176116974570533,[2, 10, 3, 11, 6, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15311464705695995,[0, 2, 10, 3, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24958591105661105,[0, 9, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨8288943937466648,[8, 10, 3, 11, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13049615089166022,[0, 9, 7, 8, 10, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨10272862225367631,[0, 9, 7, 8, 10, 3, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) (.branch (2,0) .done .done) .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14377
