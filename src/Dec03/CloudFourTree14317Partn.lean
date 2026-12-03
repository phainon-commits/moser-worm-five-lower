import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14317
def cn : Cut := ⟨14317,[(61899580330248853,62489100142917890),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16488161809813373,16658142859399078),(-6996342021120067,-6727251943384680),(7309185132185309,7479166181771014),(-9149062643003164,-8879972565267777),(2719696793371278,3059658892542687),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨6891607461107441,[0, 9, 7, 8, 10, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨14573957737422129,[0, 9, 2, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨36130816376775648,[0, 9, 7, 8, 10, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨14461212462622715,[0, 9, 7, 8, 10, 3, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) (.branch (1,0) .done .done) .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14317
