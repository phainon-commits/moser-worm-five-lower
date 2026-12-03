import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22400
def cn : Cut := ⟨22400,[(62489100142917890,63668139768255964),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-7265432098855454,-6996342021120067),(8159090380113834,8499052479285243),(-11839963420357035,-11570873342621648),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨4070870212339488,[2, 10, 1, 5, 12, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨6331790715990087,[0, 9, 7, 10, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨25808558392737503,[0, 6, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨35452502935875554,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨393871780985302,[0, 9, 2, 10, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22400
