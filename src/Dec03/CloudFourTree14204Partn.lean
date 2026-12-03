import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14204
def cn : Cut := ⟨14204,[(61310060517579817,62489100142917890),(311266461089251372,313035020527258482),(5305678314021330,6189958033024885),(16658142859399078,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,8839014578456653),(-11301783264886261,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨19527415446387201,[0, 9, 7, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨15698284122583747,[0, 9, 2, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨36831894468956987,[7, 3, 5, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14204
