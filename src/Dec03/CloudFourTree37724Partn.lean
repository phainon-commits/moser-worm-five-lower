import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37724
def cn : Cut := ⟨37724,[(61899580330248853,62489100142917890),(208358408790212653,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6996342021120067,-6861796982252374),(7309185132185309,7479166181771014),(-9014517604135471,-8879972565267777),(2549715743785573,2719696793371278),(-1883630544147711,-1749085505280018)]⟩
def fn : AnnotatedLeaf := [⟨⟨24912097698902695,[0, 9, 7, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19653602855219412,[0, 9, 7, 8, 10, 3, 11, 6, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨10985271174069500,[0, 9, 2, 8, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6366343488477204,[0, 9, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5095864891473990,[0, 9, 7, 2, 8, 10, 3, 11, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨2876367616584259,[0, 9, 7, 2, 8, 3, 11, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1698678370293693,[0, 8, 10, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨469367942907183,[0, 9, 2, 8, 10, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree37724
