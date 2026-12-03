import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22706
def cn00 : Cut := ⟨22706,[(61310060517579817,63668139768255964),(314803579965265592,316572139403272702),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,8839014578456653),(-11839963420357035,-10763603109415486),(1359848396685639,2039772595028458),(-2152720621883098,-1614540466412324)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
end FifthStrict.CloudFourTree22706
