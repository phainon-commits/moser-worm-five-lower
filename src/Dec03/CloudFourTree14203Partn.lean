import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14203
def cn : Cut := ⟨14203,[(61310060517579817,62489100142917890),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,8839014578456653),(-11839963420357035,-11301783264886261),(2039772595028458,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
def fn : AnnotatedLeaf := [⟨⟨19101990634677015,[0, 9, 2, 3, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨27045131819448225,[0, 9, 7, 3, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨25910471583802694,[0, 9, 6, 7, 3, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14203
