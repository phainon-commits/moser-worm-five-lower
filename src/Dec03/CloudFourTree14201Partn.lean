import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14201
def cn : Cut := ⟨14201,[(61310060517579817,62489100142917890),(311266461089251372,313035020527258482),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,8839014578456653),(-11839963420357035,-11301783264886261),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨27294030062048594,[2, 3, 11, 5, 12, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨26461317446141857,[0, 9, 6, 7, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨18302246529737483,[0, 9, 7, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,0) .done .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14201
