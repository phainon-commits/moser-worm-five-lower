import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14983
def cn : Cut := ⟨14983,[(61899580330248853,62489100142917890),(311266461089251372,313035020527258482),(5305678314021330,5747818173523107),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,7819128280942424),(-11301783264886261,-10763603109415486),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨6554593956231458,[0, 9, 6, 7, 10, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨13174669314361643,[0, 9, 6, 7, 1, 11, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨11675288771225565,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨28025996489867851,[0, 9, 2, 10, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨12627045506241416,[7, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14983
