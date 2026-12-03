import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37722
def cn : Cut := ⟨37722,[(61899580330248853,62489100142917890),(208358408790212653,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6861796982252374,-6727251943384680),(6969223033013899,7139204082599604),(-8879972565267777,-8610882487532389),(2549715743785573,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨26890278800545746,[0, 9, 7, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20239423486891132,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨13500089768733192,[0, 7, 8, 10, 1, 3, 11, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8912929809630204,[0, 9, 8, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2514872172127662,[0, 9, 7, 8, 2, 10, 3, 11, 4, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 8 true) .terminal .terminal) (.cut 0 2 true (.side 3 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal)))⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree37722
