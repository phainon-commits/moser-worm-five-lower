import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36572
def cn10 : Cut := ⟨36572,[(61899580330248853,62489100142917890),(84890853024341283,86659412462348393),(4863538454519552,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(5439393586742556,6119317785085375),(-10763603109415486,-10225422953944712),(2719696793371278,3059658892542687),(-2152720621883098,-1614540466412324)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
end FifthStrict.CloudFourTree36572
