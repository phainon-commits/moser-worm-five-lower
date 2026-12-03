import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37723
def cn : Cut := ⟨37723,[(61899580330248853,62489100142917890),(208358408790212653,208690013684838987),(4863538454519552,5305678314021330),(16488161809813373,16658142859399078),(-6996342021120067,-6861796982252374),(7309185132185309,7479166181771014),(-9014517604135471,-8879972565267777),(2549715743785573,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨34134392629859490,[0, 9, 7, 8, 10, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨21818310791908240,[0, 9, 2, 8, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16104890616160206,[0, 7, 8, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree37723
