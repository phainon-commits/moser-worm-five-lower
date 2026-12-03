import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22706
def cn1 : Cut := ⟨22706,[(61310060517579817,63668139768255964),(314803579965265592,316572139403272702),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8839014578456653,9518938776799473),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨2318321727176400,[0, 9, 6, 2, 7, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨17054623638698912,[0, 9, 2, 7, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨52684648672052622,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.rotate 7 .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,1) .done .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
end FifthStrict.CloudFourTree22706
