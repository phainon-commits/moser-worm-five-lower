import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22401
def cn : Cut := ⟨22401,[(62489100142917890,63668139768255964),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-7534522176590841,-7265432098855454),(8159090380113834,8499052479285243),(-11839963420357035,-11301783264886261),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨19639658820404482,[0, 9, 6, 7, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28065021817901458,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨13601966929119841,[0, 9, 2, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨10750946470502153,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.rotate 6 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22401
