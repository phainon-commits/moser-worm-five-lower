import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36572
def cn00 : Cut := ⟨36572,[(61899580330248853,62489100142917890),(84890853024341283,86659412462348393),(4863538454519552,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(5439393586742556,6119317785085375),(-10763603109415486,-10225422953944712),(2719696793371278,3059658892542687),(-2152720621883098,-1614540466412324)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨17299897312510478,[0, 8, 5, 3, 11, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6999547935536406,[0, 8, 5, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨3698398816207509,[0, 8, 5, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨44059749973673541,[0, 9, 5, 10, 1, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
end FifthStrict.CloudFourTree36572
