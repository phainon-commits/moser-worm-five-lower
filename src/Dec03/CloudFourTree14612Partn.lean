import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14612
def cn : Cut := ⟨14612,[(61310060517579817,62489100142917890),(311266461089251372,313035020527258482),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(8159090380113834,8839014578456653),(-11839963420357035,-11301783264886261),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨10809027362814894,[0, 6, 7, 10, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨8298251328667458,[0, 9, 7, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19841072949703337,[7, 10, 1, 5, 12, 0, 9, 2]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1347439684022980,[7, 10, 3, 4, 12, 0, 9, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨726223455038225,[7, 3, 4, 12, 0, 6, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨31035579257681039,[0, 9, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (2,0) (.branch (1,3) (.branch (2,3) .done .done) .done) .done) .done)))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14612
