import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22082
def cn111 : Cut := ⟨22082,[(61310060517579817,62489100142917890),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
def fn111 : AnnotatedLeaf := [⟨⟨37336217173611319,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24890101825888836,[0, 6, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨9831275038427780,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def tn111 : CornerProof.Search := .done
theorem checkn111 : CornerKernel.rawCheck fn111 tn111 cn111.box = true := by decide +kernel
theorem arean111 : StrictCut cn111 := physical cn111 fn111 tn111 checkn111
end FifthStrict.CloudFourTree22082
