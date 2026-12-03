import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14986
def cn : Cut := ⟨14986,[(61899580330248853,62489100142917890),(311266461089251372,313035020527258482),(5305678314021330,5747818173523107),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(7479166181771014,8159090380113834),(-11839963420357035,-10763603109415486),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn : AnnotatedLeaf := [⟨⟨1516049841038273,[0, 9, 6, 7, 3, 11, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨1396572441400678,[0, 9, 6, 7, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨20955342380739197,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨9660314155006022,[7, 1, 11, 5, 12, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨38529315219743764,[7, 10, 1, 5, 12, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩]
def tn : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (1,3) .done (.branch (2,1) .done (.branch (2,3) (.branch (2,0) .done .done) .done)))))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14986
