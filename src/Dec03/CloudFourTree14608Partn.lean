import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14608
def cn : Cut := ⟨14608,[(61310060517579817,62489100142917890),(311266461089251372,313035020527258482),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,8839014578456653),(-11301783264886261,-10763603109415486),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨334130919104552,[0, 9, 2, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨8803237055479262,[0, 9, 6, 7, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨26478025224281942,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨36442200839062178,[0, 9, 6, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14608
