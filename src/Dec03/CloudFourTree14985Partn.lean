import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14985
def cn : Cut := ⟨14985,[(61899580330248853,62489100142917890),(311266461089251372,313035020527258482),(5305678314021330,5747818173523107),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-11839963420357035,-11301783264886261),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn : AnnotatedLeaf := [⟨⟨5064574188844278,[7, 1, 11, 4, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨29035434045918778,[0, 9, 6, 7, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨6505370463935463,[7, 1, 4, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨31452215339229416,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.rotate 7 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14985
