import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14224
def cn : Cut := ⟨14224,[(61310060517579817,62489100142917890),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2039772595028458,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
def fn : AnnotatedLeaf := [⟨⟨31335571707987171,[0, 6, 7, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨40722022329940764,[0, 2, 1, 11, 5, 12]⟩,.terminal⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14224
