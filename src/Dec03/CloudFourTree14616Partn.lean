import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14616
def cn : Cut := ⟨14616,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,8839014578456653),(-11839963420357035,-10763603109415486),(1359848396685639,2039772595028458),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨22798998181960832,[0, 9, 2, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7913869884806669,[0, 9, 6, 7, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨5695367597095972,[0, 9, 7, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨35649358374064462,[0, 9, 6, 7, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14616
