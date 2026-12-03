import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35685
def cn10111 : Cut := ⟨35685,[(61310060517579817,62489100142917890),(208690013684838987,210458573122846097),(6189958033024885,7074237752028440),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-9149062643003164,-8610882487532389),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]⟩
def fn10111 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 11, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn10111 : CornerProof.Search := .done
theorem checkn10111 : CornerKernel.rawCheck fn10111 tn10111 cn10111.box = true := by decide +kernel
theorem arean10111 : StrictCut cn10111 := physical cn10111 fn10111 tn10111 checkn10111
end FifthStrict.CloudFourTree35685
