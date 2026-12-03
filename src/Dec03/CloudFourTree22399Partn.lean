import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22399
def cn : Cut := ⟨22399,[(62489100142917890,63668139768255964),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-7265432098855454,-6996342021120067),(8159090380113834,8499052479285243),(-11570873342621648,-11301783264886261),(2379734694199868,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨22731466620193486,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6180336900487369,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43145790517247079,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.rotate 6 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22399
