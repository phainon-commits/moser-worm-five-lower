import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22706
def cn0110 : Cut := ⟨22706,[(61310060517579817,63668139768255964),(314803579965265592,316572139403272702),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(8159090380113834,8839014578456653),(-11839963420357035,-11301783264886261),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn0110 : AnnotatedLeaf := [⟨⟨54283348213164429,[0, 9, 6, 7, 10, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨17774245824763506,[0, 9, 6, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def tn0110 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)
theorem checkn0110 : CornerKernel.rawCheck fn0110 tn0110 cn0110.box = true := by decide +kernel
theorem arean0110 : StrictCut cn0110 := physical cn0110 fn0110 tn0110 checkn0110
end FifthStrict.CloudFourTree22706
