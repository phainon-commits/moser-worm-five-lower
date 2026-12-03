import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14857
def cn : Cut := ⟨14857,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,4421398595017775),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨8337680163300530,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12325854274464099,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19870806507106505,[0, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨6181280278509457,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨2275886868208163,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23066085946339179,[0, 9, 6, 7, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14857
