import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14212
def cn : Cut := ⟨14212,[(61310060517579817,62489100142917890),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(8159090380113834,8839014578456653),(-11839963420357035,-11301783264886261),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn : AnnotatedLeaf := [⟨⟨6415492810809051,[7, 3, 5, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨5377464763033105,[7, 10, 3, 4, 12, 0, 9, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨19277056648887322,[7, 10, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨15239647032895102,[0, 9, 7, 10, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25747932782303354,[7, 10, 1, 11, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 6 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := (.branch (2,3) .done .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14212
