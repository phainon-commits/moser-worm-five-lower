import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35684
def cn10111 : Cut := ⟨35684,[(61310060517579817,62489100142917890),(208690013684838987,210458573122846097),(6189958033024885,7074237752028440),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-9149062643003164,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def fn10111 : AnnotatedLeaf := [⟨⟨36149024466097904,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨1683812169749556,[0, 9, 7, 8, 10, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨34224757402080475,[0, 9, 7, 8, 10, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩]
def tn10111 : CornerProof.Search := .done
theorem checkn10111 : CornerKernel.rawCheck fn10111 tn10111 cn10111.box = true := by decide +kernel
theorem arean10111 : StrictCut cn10111 := physical cn10111 fn10111 tn10111 checkn10111
end FifthStrict.CloudFourTree35684
