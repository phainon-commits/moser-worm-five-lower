import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36695
def cn : Cut := ⟨36695,[(62489100142917890,63668139768255964),(312150740808254927,313035020527258482),(5305678314021330,6189958033024885),(16318180760227669,16658142859399078),(-6727251943384680,-6458161865649292),(8159090380113834,8499052479285243),(-11301783264886261,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨923689508552787,[0, 9, 7, 1, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨50484725137927912,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨12988958866952724,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7660220524494511,[0, 9, 2, 10, 1, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree36695
